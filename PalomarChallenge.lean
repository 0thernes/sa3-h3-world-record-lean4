module

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarChallenge.lean` — Self-contained, zero-import Palomar Comparator
statement file (≤1000 lines, ≤100 KiB) specifying the headline theorems on the
world-record `1616 / 4195` Round-3 Sherali-Adams (`SA_3(H_3)`) lower bound,
universal two-special-face affine rigidity, and exact three-tier progression.
Intentionally contains `sorry` stubs discharged in `PalomarSolution.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace PalomarChallenge

/-- Finite integer sum `∑_{t=0}^{n-1} f(t)`. -/
def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

/-- Inclusion-exclusion Sherali-Adams atom `E[∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)]`. -/
def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

/-- Multiply an atom by `x_e` using Boolean idempotence. -/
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

/-- Linear face equation `a * x + b * y + c * z = 0` for each of the four triple faces of a 4-tuple. -/
def faceRow (face : Nat) (p q : Int) : Int × Int × Int :=
  match face with
  | 0 => (q, -p, 0)
  | 1 => (q, -p, -p)
  | 2 => (q, q, -p)
  | _ => (0, q, -p)

/-- Integer 3D cross product `r₁ × r₂`. -/
def cross3 (r₁ r₂ : Int × Int × Int) : Int × Int × Int :=
  let (a₁, b₁, c₁) := r₁
  let (a₂, b₂, c₂) := r₂
  (b₁ * c₂ - c₁ * b₂, c₁ * a₂ - a₁ * c₂, a₁ * b₂ - b₁ * a₂)

/-- Linear evaluation `a * x + b * y + c * z`. -/
def dot3 (r : Int × Int × Int) (x y z : Int) : Int :=
  r.1 * x + r.2.1 * y + r.2.2 * z

/-- Target 1: Existence of a permutation-invariant `1616 / 4195` pseudo-distribution with
    unconditional all-`N` four-site Sherali-Adams atom nonnegativity and full `SA_3(H_3(6))` feasibility. -/
theorem target_all_N_atoms_and_interval6_sa3 :
    ∃ y : List Nat → Int,
      (∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂) ∧
      y [] = (4195 : Int) ∧
      (∀ N : Nat, sumR N (fun i => y [i]) = 1616 * (N : Int)) ∧
      (∀ I J : List Nat, I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
        I.length + J.length ≤ 4 → 0 ≤ saAtom y I J) ∧
      SARoundSymFeasible 3 3 6 4195 y := by
  sorry

/-- Target 2: Universal Two-Special-Face Affine Rigidity — any two distinct positive integer
    triple-face ratio constraints force positive 4-tuple gaps `(x, y, z)` onto a unique positive ray. -/
theorem target_two_face_rigidity :
    ∀ (i j : Nat), i < j → j < 4 →
      ∀ (p₁ q₁ p₂ q₂ x y z : Int),
        0 < p₁ → 0 < q₁ → 0 < p₂ → 0 < q₂ →
        0 < x → 0 < y → 0 < z →
        dot3 (faceRow i p₁ q₁) x y z = 0 →
        dot3 (faceRow j p₂ q₂) x y z = 0 →
        let v := cross3 (faceRow i p₁ q₁) (faceRow j p₂ q₂)
        0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
        v.2.1 * x = v.1 * y ∧ v.2.2 * x = v.1 * z ∧ v.2.2 * y = v.2.1 * z := by
  sorry

/-- Target 3: Exact three-tier world-record progression `952/2475 < 624/1621 < 2458/6383 < 1616/4195 < 7776/20165`
    closing `600917 / 1017707 ∈ (59.046%, 59.047%)` of `[952/2475, 7776/20165]`. -/
theorem target_record_ladder_and_gap :
    (952 * 1621 < 624 * 2475 ∧ 624 * 6383 < 2458 * 1621 ∧
     2458 * 4195 < 1616 * 6383 ∧ 1616 * 20165 < 7776 * 4195) ∧
    (59046 * 1017707 < 600917 * 100000 ∧ 600917 * 100000 < 59047 * 1017707) := by
  sorry

end PalomarChallenge
