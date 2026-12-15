module

/-!
# Round-3 Sherali-Adams (`SA_3(H_3)`) Definitions and World-Record `1616/4195` Pseudo-Distribution

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` definitions matching the
verbatim `SARoundFeasible` / `SARoundSymFeasible` specification of `SAHierarchyExact` and
`RookFolnerSA`, together with the exact integer-scaled (`D = 4195`) affine-invariant
12-ratio pseudo-distribution `y1616` achieving singleton density `1616 / 4195 ≈ 0.3852205006`
(closing `59.05%` of the open `[952/2475, 7776/20165]` bracket for all `N ≥ 1`).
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
  (1, 2, 1, 120),
  (1, 2, 4, 70),
  (1, 2, 5, 78),
  (1, 2, 6, 84),
  (1, 2, 7, 38),
  (1, 2, 8, 49),
  (1, 2, 9, 27),
  (1, 2, 10, 50),
  (1, 2, 12, 18),
  (1, 2, 14, 74),
  (1, 2, 15, 2),
  (1, 2, 18, 20),
  (1, 2, 21, 74),
  (1, 3, 2, 4),
  (1, 3, 6, 34),
  (1, 3, 8, 38),
  (1, 3, 12, 40),
  (1, 4, 2, 42),
  (1, 4, 8, 35),
  (1, 4, 10, 21),
  (1, 5, 2, 4),
  (1, 5, 3, 3),
  (1, 5, 10, 4),
  (1, 5, 12, 1),
  (1, 6, 1, 96),
  (1, 6, 3, 34),
  (1, 6, 12, 26),
  (1, 6, 14, 10),
  (1, 7, 1, 72),
  (1, 7, 2, 58),
  (1, 7, 4, 78),
  (1, 7, 10, 30),
  (1, 7, 14, 74),
  (1, 7, 16, 74),
  (1, 7, 49, 14),
  (1, 7, 56, 14),
  (2, 1, 2, 80),
  (2, 1, 4, 24),
  (2, 1, 5, 4),
  (2, 1, 6, 58),
  (2, 1, 7, 78),
  (2, 1, 9, 26),
  (2, 1, 11, 42),
  (2, 1, 12, 54),
  (2, 1, 13, 74),
  (2, 1, 15, 20),
  (2, 1, 21, 74),
  (2, 4, 3, 34),
  (2, 4, 5, 25),
  (2, 4, 15, 44),
  (2, 5, 10, 74),
  (2, 5, 14, 40),
  (2, 6, 3, 18),
  (2, 8, 5, 74),
  (2, 8, 35, 58),
  (2, 12, 7, 10),
  (2, 14, 7, 74),
  (3, 1, 5, 34),
  (3, 1, 7, 46),
  (3, 1, 8, 32),
  (3, 2, 4, 82),
  (3, 4, 8, 1),
  (3, 4, 10, 2),
  (3, 4, 14, 43),
  (3, 4, 17, 21),
  (3, 5, 4, 29),
  (3, 5, 10, 4),
  (3, 5, 16, 49),
  (3, 6, 8, 20),
  (3, 6, 10, 4),
  (3, 7, 5, 20),
  (3, 7, 14, 82),
  (3, 8, 4, 19),
  (3, 11, 7, 18),
  (3, 13, 8, 74),
  (3, 14, 7, 54),
  (4, 1, 7, 70),
  (4, 1, 10, 17),
  (4, 1, 15, 34),
  (4, 2, 5, 38),
  (4, 2, 15, 36),
  (4, 2, 21, 42),
  (4, 3, 5, 18),
  (4, 3, 6, 15),
  (4, 3, 9, 40),
  (4, 3, 21, 25),
  (4, 5, 10, 24),
  (4, 5, 18, 19),
  (4, 5, 23, 32),
  (4, 8, 9, 2),
  (4, 8, 15, 23),
  (4, 10, 7, 34),
  (4, 14, 9, 5),
  (5, 1, 7, 6),
  (5, 1, 9, 16),
  (5, 1, 12, 62),
  (5, 2, 8, 3),
  (5, 2, 14, 58),
  (5, 3, 7, 21),
  (5, 3, 16, 5),
  (5, 4, 6, 34),
  (5, 4, 8, 4),
  (5, 4, 18, 62),
  (5, 4, 28, 2),
  (5, 4, 31, 2),
  (5, 7, 6, 22),
  (5, 7, 14, 24),
  (5, 7, 24, 8),
  (5, 10, 6, 22),
  (5, 10, 8, 26),
  (5, 10, 9, 26),
  (5, 10, 12, 22),
  (5, 10, 14, 8),
  (5, 10, 21, 14),
  (6, 1, 11, 22),
  (6, 1, 14, 54),
  (6, 2, 7, 32),
  (6, 3, 7, 16),
  (6, 5, 7, 74),
  (6, 5, 10, 2),
  (7, 1, 13, 74),
  (7, 1, 16, 74),
  (7, 1, 48, 10),
  (7, 1, 56, 14),
  (7, 2, 12, 46),
  (7, 2, 14, 34),
  (7, 4, 10, 42),
  (7, 5, 9, 18),
  (7, 5, 10, 26),
  (7, 5, 24, 22),
  (7, 6, 8, 42),
  (7, 14, 10, 74),
  (7, 49, 8, 14),
  (8, 3, 21, 2),
  (8, 4, 15, 39),
  (8, 7, 9, 23),
  (8, 7, 49, 58),
  (8, 10, 9, 5),
  (8, 10, 45, 82),
  (8, 20, 15, 82),
  (9, 5, 10, 52),
  (9, 8, 10, 20),
  (10, 4, 21, 82),
  (10, 5, 12, 23),
  (10, 5, 21, 74),
  (14, 7, 15, 16)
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

/-- The world-record Round-3 Sherali-Adams pseudo-distribution `y1616` (`D = 4195`, `a = 1616`). -/
def y1616 (L : List Nat) : Int :=
  y1616Sorted (sortDedup L)

end SA3Record
