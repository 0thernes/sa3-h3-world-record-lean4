#!/usr/bin/env python3
"""Generate SA3Record/SA3Defs.lean deterministically from data/cert_sa3_world_record.json."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
data = json.loads((ROOT / "data" / "cert_sa3_world_record.json").read_text(encoding="utf-8"))["tier3_p12"]
q1 = data["q1_nonzero"]
# The table is generated. Refuse to silently retain stale fixed parameters.
if [data[k] for k in ("D", "a", "b", "gen_t")] != [4195, 1616, 508, 116]:
    raise ValueError("The certificate has unexpected moments.")
if data["ratios"] != [[1,2],[1,3],[1,7],[1,6],[3,4],[2,7],[1,5],[2,5],[3,5],[1,4],[4,5],[5,7]]:
    raise ValueError("The certificate has unexpected ratios.")
if data["tri_weights"] != [208,124,168,112,94,92,96,116,94,112,116,108]:
    raise ValueError("The triple weights have changed.")
if data["q0"] != [{"faces": [3,3,3,i], "w": v}
                   for i,v in enumerate([34,42,32,58,16,0,34,0,0,42,34,0,0],3)]:
    raise ValueError("The generic quadruple weights have changed.")
if len(q1) != 146 or len({tuple(e["gaps"]) for e in q1}) != 146:
    raise ValueError("Expected exactly 146 distinct gap triples.")
if any(len(e["gaps"]) != 3 or any(type(x) is not int or x <= 0 for x in [*e["gaps"], e["w"]])
       for e in q1):
    raise ValueError("Expected three positive integer gaps and a positive integer weight.")

header = """module

/-!
# Round-3 Sherali-Adams (`SA_3(H_3)`) Definitions and the `1616/4195` Pseudo-Distribution

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` definitions matching the
verbatim `SARoundFeasible` / `SARoundSymFeasible` specification of `SAHierarchyExact` and
`RookFolnerSA`, together with the exact integer-scaled (`D = 4195`) affine-invariant
12-ratio pseudo-distribution `y1616` achieving singleton density `1616 / 4195 ≈ 0.3852205006`
(about `59.05%` of the way from `952/2475` to `7776/20165`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SA3Record

/-! ## Section 1. Finite Integer Sums and Sherali-Adams Feasibility -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

/-- Inclusion-exclusion Sherali-Adams atom `E[∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)]`. -/
def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

/-- Multiply an atom by `x_e` using Boolean idempotence `x_e^2 = x_e`, `x_e(1 - x_e) = 0`. -/
def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

/-- Full Round-`r` Sherali-Adams LP relaxation of the `k`-AP hypergraph `H_k(N)` scaled by `D > 0`. -/
structure SARoundFeasible (k r N D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  y_empty : y [] = (D : Int)
  atom_nonneg : ∀ I J : List Nat, I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r + 1 → 0 ≤ saAtom y I J
  ap_lift_nonneg : ∀ (a d : Nat) (I J : List Nat),
    0 < d → a + (k - 1) * d < N →
    I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom y I J - sumR k (fun t => saAtomMulX y I J (a + t * d))

/-- Full Round-`r` Sherali-Adams feasibility with set-membership permutation invariance. -/
structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

/-! ## Section 2. Canonical Sorted Deduplication (Permutation Invariance) -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

/-! ## Section 3. Exact `1616 / 4195` (`D = 4195`) 12-Ratio Pseudo-Distribution -/

def D1616 : Nat := 4195
def W_unit : Int := 4195
def W_single : Int := 1616
def W_pair : Int := 508
def W_genTri : Int := 116

/-- Triple ratio classification from positive gaps `(p, q)` (`p > 0, q > 0`):
    - `0` = 3-AP (`p = q`, moment vanishes)
    - `3` = generic non-AP triple
    - `4..15` = the 12 special triple ratios `(1:2, 1:3, 1:7, 1:6, 3:4, 2:7, 1:5, 2:5, 3:5, 1:4, 4:5, 5:7)`. -/
def triClassGaps (p q : Nat) : Nat :=
  if p == q then 0
  else if 2 * p == q || p == 2 * q then 4
  else if 3 * p == q || p == 3 * q then 5
  else if 7 * p == q || p == 7 * q then 6
  else if 6 * p == q || p == 6 * q then 7
  else if 4 * p == 3 * q || 3 * p == 4 * q then 8
  else if 7 * p == 2 * q || 2 * p == 7 * q then 9
  else if 5 * p == q || p == 5 * q then 10
  else if 5 * p == 2 * q || 2 * p == 5 * q then 11
  else if 5 * p == 3 * q || 3 * p == 5 * q then 12
  else if 4 * p == q || p == 4 * q then 13
  else if 5 * p == 4 * q || 4 * p == 5 * q then 14
  else if 7 * p == 5 * q || 5 * p == 7 * q then 15
  else 3

def triWeightOfClass : Nat → Int
  | 0 => 0
  | 3 => 116
  | 4 => 208
  | 5 => 124
  | 6 => 168
  | 7 => 112
  | 8 => 94
  | 9 => 92
  | 10 => 96
  | 11 => 116
  | 12 => 94
  | 13 => 112
  | 14 => 116
  | 15 => 108
  | _ => 0

/-- Exact quadruple weight for the 13 non-AP classes with at most 1 special face.
    Argument `fMax` is the maximum face class among the 4 sorted faces `(3, 3, 3, fMax)`. -/
def quadWeightKind0 (fMax : Nat) : Int :=
  match fMax with
  | 3 => 34
  | 4 => 42
  | 5 => 32
  | 6 => 58
  | 7 => 16
  | 9 => 34
  | 12 => 42
  | 13 => 34
  | _ => 0

/-- Canonical primitive gap triple `(a, b, c)` up to reversal `(a, b, c) ↔ (c, b, a)`. -/
def canonGap3 (x y z : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd (Nat.gcd x y) z
  let a := x / g
  let b := y / g
  let c := z / g
  if a ≤ c then (a, b, c) else (c, b, a)

/-- The 146 nonzero exact integer quadruple weights among all 960 two-special-face shapes
    (all remaining 814 two-special-face shapes have exact weight `0`). -/
def quadKind1Table : List (Nat × Nat × Nat × Int) := [
"""

body = ",\n".join(
    f"  ({e['gaps'][0]}, {e['gaps'][1]}, {e['gaps'][2]}, {e['w']})"
    for e in q1
)

footer = """
]

def lookupQuad1 (a b c : Nat) : List (Nat × Nat × Nat × Int) → Int
  | [] => 0
  | (a', b', c', w) :: rest =>
    if a == a' && b == b' && c == c' then w else lookupQuad1 a b c rest

def quadKind1Nonzero (a b c : Nat) : Int :=
  lookupQuad1 a b c quadKind1Table

/-- Quadruple weight from strictly increasing sites `x0 < x1 < x2 < x3` via their 3 positive gaps. -/
def quadWeightGaps (x y z : Nat) : Int :=
  let f0 := triClassGaps x y
  let f1 := triClassGaps x (y + z)
  let f2 := triClassGaps (x + y) z
  let f3 := triClassGaps y z
  if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 then 0
  else
    let nSpec := (if 4 ≤ f0 then 1 else 0) + (if 4 ≤ f1 then 1 else 0) +
                 (if 4 ≤ f2 then 1 else 0) + (if 4 ≤ f3 then 1 else 0)
    if 2 ≤ nSpec then
      let (a, b, c) := canonGap3 x y z
      quadKind1Nonzero a b c
    else
      let fMax := max (max f0 f1) (max f2 f3)
      quadWeightKind0 fMax

/-- Evaluate `y1616` on a strictly sorted duplicate-free list. -/
def y1616Sorted : List Nat → Int
  | [] => W_unit
  | [_] => W_single
  | [_, _] => W_pair
  | [x0, x1, x2] => triWeightOfClass (triClassGaps (x1 - x0) (x2 - x1))
  | [x0, x1, x2, x3] => quadWeightGaps (x1 - x0) (x2 - x1) (x3 - x2)
  | _ => 0

/-- The Round-3 Sherali-Adams pseudo-distribution `y1616` (`D = 4195`, `a = 1616`). -/
def y1616 (L : List Nat) : Int :=
  y1616Sorted (sortDedup L)

end SA3Record
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the existing module without rewriting it")
    args = parser.parse_args()
    out = ROOT / "SA3Record" / "SA3Defs.lean"
    generated = header + body + footer
    if args.check:
        if out.read_text(encoding="utf-8") != generated:
            raise SystemExit("The Lean module differs from the generated definitions.")
        print("The Lean definitions match the generator and certificate.")
    else:
        out.write_bytes(generated.encode("utf-8"))
        print(f"Wrote {out.name} ({len(generated.splitlines())} lines)")


if __name__ == "__main__":
    main()
