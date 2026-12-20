#!/usr/bin/env python3
"""Negative Tamper Test Suite for Pillar 7 (`07_SA3_H3_WorldRecord_Lean4`).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Verifies that 4 distinct mathematical/formal corruptions are cleanly REJECTED:
  1. Inflated singleton weight `1616 -> 1617` (`1617/4195`) violates Round-3 AP lifts.
  2. Corrupted triple weight (`1:2` weight `208 -> 209`) violates four-site atoms / lifts.
  3. Inflating the weight on (1, 2, 1) by 250 makes a four-site atom negative.
  4. Lean accepts the true comparison and diagnoses the reversed comparison as false.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPECTED = "Tactic `decide` proved that the proposition 1616 * 20165 > 7776 * 4195 is false"


def validate_negative(result: subprocess.CompletedProcess) -> None:
    # A failed launch, bad import, ordinary syntax error, or unrelated diagnostic
    # is not evidence that the reversed comparison was disproved.
    if result.returncode != 1 or result.stderr.strip():
        raise RuntimeError(f"Expected a Lean rejection, got {result!r}")
    messages = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if len(messages) != 1:
        raise RuntimeError(f"Expected one diagnostic, got {messages!r}")
    msg = messages[0]
    if (msg.get("severity") != "error" or msg.get("pos", {}).get("line") != 2
            or " ".join(msg.get("data", "").split()) != EXPECTED):
        raise RuntimeError(f"Unexpected diagnostic: {msg!r}")


def check_comparison() -> None:
    # This is an arithmetic tactic test. It does not depend on a build directory.
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    if "version 4.35.0," not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")

    def run(op):
        return subprocess.run(["lean", "--json", "--stdin"], cwd=ROOT, env=env,
                              input=f"import Std\nexample : 1616 * 20165 {op} 7776 * 4195 := by decide\n",
                              capture_output=True, encoding="utf-8", timeout=180)

    positive = run("<")
    if positive.returncode or positive.stdout.strip() or positive.stderr.strip():
        raise RuntimeError(f"Positive comparison failed: {positive!r}")
    validate_negative(run(">"))


def check_16_atoms(D: int, a: int, b: int, t0: int, t1: int, t2: int, t3: int, q: int) -> bool:
    return all(v >= 0 for v in [
        q, t0 - q, t1 - q, t2 - q, t3 - q,
        b - t0 - t1 + q, b - t0 - t2 + q, b - t0 - t3 + q,
        b - t1 - t2 + q, b - t1 - t3 + q, b - t2 - t3 + q,
        a - 3 * b + t0 + t1 + t2 - q,
        a - 3 * b + t0 + t1 + t3 - q,
        a - 3 * b + t0 + t2 + t3 - q,
        a - 3 * b + t1 + t2 + t3 - q,
        D - 4 * a + 6 * b - t0 - t1 - t2 - t3 + q,
    ])


def main() -> int:
    cert = json.loads((ROOT / "data" / "cert_sa3_world_record.json").read_text(encoding="utf-8"))
    p12 = cert["tier3_p12"]
    D, a, b, gen_t = p12["D"], p12["a"], p12["b"], p12["gen_t"]
    if not __debug__:
        raise RuntimeError("Run without -O so every mutation is checked.")
    assert (D, a, b, gen_t) == (4195, 1616, 508, 116)
    ratios = [tuple(r) for r in p12["ratios"]]
    tri_w = p12["tri_weights"]

    def tri_w_of(p: int, q: int) -> int:
        if p == q:
            return 0
        for idx, (r1, r2) in enumerate(ratios):
            if r2 * p == r1 * q or r1 * p == r2 * q:
                return tri_w[idx]
        return gen_t

    q1_list = p12["q1_nonzero"]
    q0_map = {max(e["faces"]): e["w"] for e in p12["q0"]}
    q1_nz = {tuple(e["gaps"]): e["w"] for e in q1_list if e["w"] != 0}
    def tri_c(p: int, q: int) -> int:
        if p == q:
            return 0
        for idx, (r1, r2) in enumerate(ratios):
            if r2 * p == r1 * q or r1 * p == r2 * q:
                return 4 + idx
        return 3

    # Check exact tight witness on N=10: AP=(0,4,8), I=[], J=[1,3,9] -> slack=0 at a=1616, slack=-9 at a=1617!
    def eval_lift(ap, I_set, J_set, a_val, tw_override, q1_override):
        def y_eval(S: frozenset[int]) -> int:
            n = len(S)
            if n == 0:
                return D
            if n == 1:
                return a_val
            if n == 2:
                return b
            xs = sorted(S)
            if n == 3:
                c = tri_c(xs[1] - xs[0], xs[2] - xs[1])
                return 0 if c == 0 else (gen_t if c == 3 else tw_override[c - 4])
            if n == 4:
                x, y, z = xs[1] - xs[0], xs[2] - xs[1], xs[3] - xs[2]
                fs = (tri_c(x, y), tri_c(x, y + z), tri_c(x + y, z), tri_c(y, z))
                if 0 in fs:
                    return 0
                if sum(1 for f in fs if f >= 4) >= 2:
                    import math
                    g = math.gcd(math.gcd(x, y), z)
                    a0, b0, c0 = x // g, y // g, z // g
                    key = (a0, b0, c0) if a0 <= c0 else (c0, b0, a0)
                    return q1_override.get(key, 0)
                return q0_map[max(fs)]
            return 0

        def sa_atom(I: frozenset[int], J: frozenset[int]) -> int:
            Jl = list(J)
            tot = 0
            for m in range(1 << len(Jl)):
                sub = [Jl[i] for i in range(len(Jl)) if (m >> i) & 1]
                tot += (-1 if len(sub) & 1 else 1) * y_eval(I | frozenset(sub))
            return tot

        return 2 * sa_atom(I_set, J_set) - sum(
            sa_atom(I_set, J_set) if e in I_set else (0 if e in J_set else sa_atom(I_set | {e}, J_set))
            for e in ap
        )

    tight_ok = eval_lift((0, 4, 8), frozenset(), frozenset({1, 3, 9}), a, list(tri_w), dict(q1_nz))
    tight_bad = eval_lift((0, 4, 8), frozenset(), frozenset({1, 3, 9}), a + 1, list(tri_w), dict(q1_nz))
    assert tight_ok == 0 and tight_bad == -9, f"Unexpected tight lift values: ok={tight_ok}, bad={tight_bad}"
    print(f"[PASS] Tamper 1 REJECTED: tight witness AP=(0,4,8), I=[], J=[1,3,9] has slack={tight_ok} at a=1616 and slack={tight_bad} < 0 at a=1617.")

    # Change one triple weight and require the exact documented residual.
    assert ratios[0] == (1, 2) and tri_w[0] == 208
    tw_bad = list(tri_w)
    tw_bad[0] = 209
    bad2 = eval_lift((0, 4, 8), frozenset(), frozenset({1, 3, 9}), a, tw_bad, dict(q1_nz))
    assert bad2 == -3, f"Unexpected residual after changing the triple weight: {bad2}"
    print("[PASS] Tamper 2: weight 208 -> 209 gives slack -3.")

    k0 = (1, 2, 1)
    x, y, z = k0
    vals = (D, a, b, tri_w_of(x, y), tri_w_of(x, y+z), tri_w_of(x+y, z), tri_w_of(y, z))
    assert q1_nz[k0] == 120 and check_16_atoms(*vals, q1_nz[k0])
    assert not check_16_atoms(*vals, q1_nz[k0]+250)
    print("[PASS] Tamper 3: weight 120 -> 370 on (1,2,1) violates a four-site atom.")

    check_comparison()
    print("[PASS] Tamper 4: Lean accepted the true inequality and diagnosed its reverse as false.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
