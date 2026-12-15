#!/usr/bin/env python3
"""
Cutting-Plane HiGHS + Rust Exact Solver for Sherali-Adams Round-3 on H_3([N]) (Dossier Point 26).
Goal: Beat 7776/20165 = 0.3856186461691049 and extract an exact rational integer-weighted dual
certificate suitable for zero-Mathlib Lean 4.35.0 certification!

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations
import json, subprocess, time
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

HERE = Path(__file__).resolve().parent
SEP_EXE = HERE / "sa3_sep.exe"


def canonical_code(sites):
    s = sorted(set(sites))
    n = len(s)
    if n == 0: return 0
    if n == 1: return 1
    if n == 2: return 2
    if n == 3:
        g0, g1 = s[1] - s[0], s[2] - s[1]
        if g0 == g1: return None
        g = gcd(g0, g1)
        a, b = g0 // g, g1 // g
        x, y = (a, b) if a <= b else (b, a)
        return (3 << 48) | (x << 16) | y
    if (s[0] + s[2] == 2 * s[1] or s[0] + s[3] == 2 * s[1] or
        s[0] + s[3] == 2 * s[2] or s[1] + s[3] == 2 * s[2]):
        return None
    g0, g1, g2 = s[1] - s[0], s[2] - s[1], s[3] - s[2]
    g = gcd(gcd(g0, g1), g2)
    a, b, c = g0 // g, g1 // g, g2 // g
    x, y, z = (a, b, c) if (a, b, c) <= (c, b, a) else (c, b, a)
    return (4 << 48) | (x << 32) | (y << 16) | z


def lift_vector(a, d, x, y, z, mask):
    edge = (a, a + d, a + 2 * d)
    u = (x, y, z)
    pos = [v for i, v in enumerate(u) if mask & (1 << i)]
    neg = [v for v in u if v not in pos]
    tot = Counter()
    for r in range(len(neg) + 1):
        sgn = 1 if r % 2 == 0 else -1
        for part in combinations(neg, r):
            sites = pos + list(part)
            cb = canonical_code(sites)
            if cb is not None:
                tot[cb] += 2 * sgn
            for v in edge:
                ce = canonical_code(sites + [v])
                if ce is not None:
                    tot[ce] -= sgn
    return {k: v for k, v in tot.items() if v != 0}


def main():
    # Seed with Angle14's 35 rows + all primitive lifts up to W=12!
    a14 = json.loads(Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lab\sa3-angle14\upper.json").read_text())
    row_specs = set()
    for w, a, d, x, y, z, mask in a14:
        row_specs.add((a, d, x, y, z, mask))

    W0 = 12
    for d in range(1, W0 // 2 + 1):
        for a in range(0, W0 - 2 * d + 1):
            xs = [0] if a > 0 else range(0, W0 - 1)
            for x in xs:
                for y in range(x + 1, W0):
                    for z in range(y + 1, W0 + 1):
                        if gcd(a, d, x, y, z) > 1: continue
                        for mask in range(8):
                            row_specs.add((a, d, x, y, z, mask))

    row_list = sorted(row_specs)
    row_vecs = [lift_vector(*r) for r in row_list]
    # Remove empty rows
    kept = [(r, v) for r, v in zip(row_list, row_vecs) if v]
    row_list = [r for r, _ in kept]
    row_vecs = [v for _, v in kept]
    row_specs = set(row_list)

    for W_target, n_rounds in [(30, 8), (42, 10), (54, 8)]:
        print(f"\n=== CUTTING-PLANE STAGE: W={W_target} (starting rows={len(row_list)}) ===", flush=True)
        for rnd in range(n_rounds):
            pats = sorted({k for v in row_vecs for k in v if k != 0})
            pidx = {p: i for i, p in enumerate(pats)}
            n_vars = len(pats)
            n_rows = len(row_vecs)
            ri, cj, vv = [], [], []
            b_ub = np.zeros(n_rows, dtype=np.float64)
            for idx, vec in enumerate(row_vecs):
                c0 = 0.0
                for k, val in vec.items():
                    if k == 0:
                        c0 = float(val)
                    else:
                        ri.append(idx); cj.append(pidx[k]); vv.append(float(-val))
                b_ub[idx] = c0
            A_ub = csc_matrix((vv, (ri, cj)), shape=(n_rows, n_vars))
            c_obj = np.zeros(n_vars, dtype=np.float64)
            c_obj[pidx[1]] = -1.0
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, 1), method="highs")
            assert res.success, f"LP failed: {res.message}"
            opt = -res.fun
            y_sol = res.x
            # Dual multipliers on rows (ineqlin.marginals <= 0 for <= constraints with min c^T x!)
            duals = -res.ineqlin.marginals
            nz_duals = [(float(duals[i]), row_list[i]) for i in range(n_rows) if duals[i] > 1e-11]
            nz_duals.sort(reverse=True)
            print(f"  [W={W_target} rnd {rnd}] rows={n_rows:6d}, pats={n_vars:5d}, opt={opt:.12f}, active_duals={len(nz_duals)} (Angle14=0.385618646169, LB=0.384646464646)", flush=True)

            # Write y_sol to file and run Rust separator!
            y_path = HERE / "tmp_y.txt"
            out_path = HERE / "tmp_viols.txt"
            y3_vals = [y_sol[pidx[p]] for p in pats if (p >> 48) == 3]
            y4_vals = [y_sol[pidx[p]] for p in pats if (p >> 48) == 4]
            def3 = float(np.median(y3_vals)) if y3_vals else 0.0
            def4 = float(np.median(y4_vals)) if y4_vals else 0.0
            lines = [f"DEF3 {def3:.17g}", f"DEF4 {def4:.17g}"]
            for p, i in pidx.items():
                lines.append(f"{p} {y_sol[i]:.17g}")
            y_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

            p = subprocess.run([str(SEP_EXE), str(W_target), str(y_path), str(out_path), "3000"],
                               capture_output=True, text=True, check=True)
            print("    sep:", p.stdout.strip(), flush=True)
            added = 0
            for ln in out_path.read_text(encoding="utf-8").splitlines():
                parts = ln.split()
                if len(parts) != 7: continue
                spec = tuple(int(z) for z in parts[1:])
                if spec not in row_specs:
                    vec = lift_vector(*spec)
                    if vec:
                        row_specs.add(spec)
                        row_list.append(spec)
                        row_vecs.append(vec)
                        added += 1
            if added == 0:
                print(f"  Converged at W={W_target}! Saving active dual basis ({len(nz_duals)} rows)...", flush=True)
                (HERE / f"sa3_basis_W{W_target}.json").write_text(
                    json.dumps({"W": W_target, "opt": opt, "active_duals": nz_duals}, indent=2), encoding="utf-8"
                )
                break
        else:
            (HERE / f"sa3_basis_W{W_target}.json").write_text(
                json.dumps({"W": W_target, "opt": opt, "active_duals": nz_duals}, indent=2), encoding="utf-8"
            )


if __name__ == "__main__":
    main()
