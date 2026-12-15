#!/usr/bin/env python3
"""
True Full Sherali-Adams Round-3 LP on H_3([N]):
Includes BOTH:
  (A) Degree-4 atom nonnegativity: prod_{i in I} x_i * prod_{j in J} (1 - x_j) >= 0 (|I u J| <= 4)
  (B) Lifted edge inequalities:   prod_{i in I} x_i * prod_{j in J} (1 - x_j) * (2 - x_a - x_{a+d} - x_{a+2d}) >= 0 (|I u J| <= 3)
Uses HiGHS sparse simplex to beat Angle14 (7776/20165 = 0.385618646169) and check convergence to 952/2475!
"""
from __future__ import annotations
import json, time
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

HERE = Path(__file__).resolve().parent


def canonical(sites):
    s = sorted(set(sites))
    n = len(s)
    if n == 0: return ()
    if n == 1: return (0,)
    if n == 2: return (1,)
    if any(i + k == 2 * j for i, j, k in combinations(s, 3)):
        return None
    gaps = [v - u for u, v in zip(s, s[1:])]
    g = gcd(*gaps)
    q = tuple(x // g for x in gaps)
    return min(q, q[::-1])


def solve_full_sa3(W: int):
    t0 = time.time()
    row_map = {}  # canonical sparse tuple -> metadata

    # 1. ALL degree-4 non-edge atom nonnegativity constraints on [0, W] (primitive, min=0, gcd=1)
    #    For every 4-set (0, x, y, z) with gcd(x, y, z) == 1 and every mask in 0..15:
    for x in range(1, W - 1):
        for y in range(x + 1, W):
            gxy = gcd(x, y)
            for z in range(y + 1, W + 1):
                if gcd(gxy, z) > 1: continue
                u = (0, x, y, z)
                for mask in range(16):
                    pos = [u[i] for i in range(4) if (mask >> i) & 1]
                    if len(pos) >= 3 and any(i + k == 2 * j for i, j, k in combinations(pos, 3)):
                        continue
                    neg = [u[i] for i in range(4) if not ((mask >> i) & 1)]
                    tot = Counter()
                    for r in range(len(neg) + 1):
                        sgn = 1 if r % 2 == 0 else -1
                        for part in combinations(neg, r):
                            c = canonical(pos + list(part))
                            if c is not None:
                                tot[c] += sgn
                    items = tuple(sorted((k, v) for k, v in tot.items() if v != 0))
                    if items and items not in row_map:
                        row_map[items] = ("ATOM", 0, x, y, z, mask)

    # 2. ALL lifted edge inequalities on [0, W] (primitive, min=0, gcd=1)
    for d in range(1, W // 2 + 1):
        for a in range(0, W - 2 * d + 1):
            edge = (a, a + d, a + 2 * d)
            xs = [0] if a > 0 else range(0, W - 1)
            for x in xs:
                gadx = gcd(gcd(a, d), x)
                for y in range(x + 1, W):
                    gadxy = gcd(gadx, y)
                    for z in range(y + 1, W + 1):
                        if gcd(gadxy, z) > 1: continue
                        u = (x, y, z)
                        for mask in range(8):
                            pos = [u[i] for i in range(3) if (mask >> i) & 1]
                            if len(pos) == 3 and pos[0] + pos[2] == 2 * pos[1]:
                                continue
                            neg = [u[i] for i in range(3) if not ((mask >> i) & 1)]
                            tot = Counter()
                            for r in range(len(neg) + 1):
                                sgn = 1 if r % 2 == 0 else -1
                                for part in combinations(neg, r):
                                    sites = pos + list(part)
                                    c = canonical(sites)
                                    if c is not None:
                                        tot[c] += 2 * sgn
                                    for v in edge:
                                        c2 = canonical(sites + [v])
                                        if c2 is not None:
                                            tot[c2] -= sgn
                            items = tuple(sorted((k, v) for k, v in tot.items() if v != 0))
                            if items and items not in row_map:
                                row_map[items] = ("EDGE", a, d, x, y, z, mask)

    pats = sorted({k for items in row_map for k, _ in items if k != ()})
    pidx = {p: i for i, p in enumerate(pats)}
    row_items = list(row_map.keys())
    row_meta = [row_map[k] for k in row_items]
    ri, cj, vv = [], [], []
    b_ub = np.zeros(len(row_items), dtype=np.float64)
    for idx, items in enumerate(row_items):
        c0 = 0.0
        for k, v in items:
            if k == ():
                c0 = float(v)
            else:
                ri.append(idx); cj.append(pidx[k]); vv.append(float(-v))
        b_ub[idx] = c0
    A_ub = csc_matrix((vv, (ri, cj)), shape=(len(row_items), len(pats)))
    c_obj = np.zeros(len(pats), dtype=np.float64)
    c_obj[pidx[(0,)]] = -1.0
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, 1), method="highs")
    assert res.success, res.message
    opt = -res.fun
    duals = -res.ineqlin.marginals
    nz = [(float(duals[i]), row_meta[i]) for i in range(len(row_items)) if duals[i] > 1e-11]
    nz.sort(reverse=True)
    n_atom = sum(1 for _, m in nz if m[0] == "ATOM")
    n_edge = sum(1 for _, m in nz if m[0] == "EDGE")
    print(f"FULL SA3 W={W:2d}: rows={len(row_items):6d}, pats={len(pats):4d}, opt={opt:.12f} "
          f"(duals={len(nz)}: {n_edge} EDGE + {n_atom} ATOM, {time.time()-t0:.2f}s) "
          f"[Angle14={7776/20165:.12f}, LB={952/2475:.12f}]", flush=True)
    if opt < 7776 / 20165 - 1e-9:
        (HERE / f"sa3_full_W{W}.json").write_text(json.dumps({"W": W, "opt": opt, "duals": nz}, indent=2), encoding="utf-8")


for W in [10, 14, 18, 22]:
    solve_full_sa3(W)
