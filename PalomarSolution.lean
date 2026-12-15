module

public import SA3Record

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Verified zero-`sorry` proofs discharging every zero-import
target signature in `PalomarChallenge.lean` via `SA3Record`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace PalomarChallenge

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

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

structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

def faceRow (face : Nat) (p q : Int) : Int × Int × Int :=
  match face with
  | 0 => (q, -p, 0)
  | 1 => (q, -p, -p)
  | 2 => (q, q, -p)
  | _ => (0, q, -p)

def cross3 (r₁ r₂ : Int × Int × Int) : Int × Int × Int :=
  let (a₁, b₁, c₁) := r₁
  let (a₂, b₂, c₂) := r₂
  (b₁ * c₂ - c₁ * b₂, c₁ * a₂ - a₁ * c₂, a₁ * b₂ - b₁ * a₂)

def dot3 (r : Int × Int × Int) (x y z : Int) : Int :=
  r.1 * x + r.2.1 * y + r.2.2 * z

private theorem sumR_eq (n : Nat) (f : Nat → Int) : sumR n f = SA3Record.sumR n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumR, SA3Record.sumR, ih]

private theorem saAtom_eq (y : List Nat → Int) :
    ∀ J I, saAtom y I J = SA3Record.saAtom y I J := by
  intro J
  induction J with
  | nil => intro _; rfl
  | cons j js ih =>
    intro I
    simp only [saAtom, SA3Record.saAtom, ih]

private theorem saAtomMulX_eq (y : List Nat → Int) (I J : List Nat) (e : Nat) :
    saAtomMulX y I J e = SA3Record.saAtomMulX y I J e := by
  unfold saAtomMulX SA3Record.saAtomMulX
  simp only [saAtom_eq]

private theorem toChalSym {k r N D : Nat} {y : List Nat → Int}
    (h : SA3Record.SARoundSymFeasible k r N D y) : SARoundSymFeasible k r N D y := by
  refine ⟨⟨h.D_pos, h.y_empty, ?_, ?_⟩, h.y_perm⟩
  · intro I J hI hJ hIN hJN hdisj hlen
    rw [saAtom_eq]; exact h.atom_nonneg I J hI hJ hIN hJN hdisj hlen
  · intro a d I J hd hN hI hJ hIN hJN hdisj hlen
    rw [saAtom_eq, sumR_eq]
    have hfn : (fun t => saAtomMulX y I J (a + t * d)) = (fun t => SA3Record.saAtomMulX y I J (a + t * d)) := by
      funext t; exact saAtomMulX_eq y I J (a + t * d)
    rw [hfn]
    exact h.ap_lift_nonneg a d I J hd hN hI hJ hIN hJN hdisj hlen

theorem target_all_N_atoms_and_interval6_sa3 :
    ∃ y : List Nat → Int,
      (∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂) ∧
      y [] = (4195 : Int) ∧
      (∀ N : Nat, sumR N (fun i => y [i]) = 1616 * (N : Int)) ∧
      (∀ I J : List Nat, I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
        I.length + J.length ≤ 4 → 0 ≤ saAtom y I J) ∧
      SARoundSymFeasible 3 3 6 4195 y := by
  refine ⟨SA3Record.y1616, SA3Record.y1616_perm, SA3Record.y1616_empty,
    fun N => by rw [sumR_eq]; exact SA3Record.y1616_sum_all_N N,
    fun I J hI hJ hd hl => by rw [saAtom_eq]; exact SA3Record.y1616_all_atoms_nonneg_all_N I J hI hJ hd hl,
    toChalSym SA3Record.y1616_feasible_interval_6⟩

theorem target_two_face_rigidity :
    ∀ (i j : Nat), i < j → j < 4 →
      ∀ (p₁ q₁ p₂ q₂ x y z : Int),
        0 < p₁ → 0 < q₁ → 0 < p₂ → 0 < q₂ →
        0 < x → 0 < y → 0 < z →
        dot3 (faceRow i p₁ q₁) x y z = 0 →
        dot3 (faceRow j p₂ q₂) x y z = 0 →
        let v := cross3 (faceRow i p₁ q₁) (faceRow j p₂ q₂)
        0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
        v.2.1 * x = v.1 * y ∧ v.2.2 * x = v.1 * z ∧ v.2.2 * y = v.2.1 * z :=
  fun i j hij hj p₁ q₁ p₂ q₂ x y z hp₁ hq₁ hp₂ hq₂ hx hy hz h₁ h₂ =>
    SA3Record.two_ratio_face_unique_ray i j hij hj p₁ q₁ p₂ q₂ x y z hp₁ hq₁ hp₂ hq₂ hx hy hz h₁ h₂

theorem target_record_ladder_and_gap :
    (952 * 1621 < 624 * 2475 ∧ 624 * 6383 < 2458 * 1621 ∧
     2458 * 4195 < 1616 * 6383 ∧ 1616 * 20165 < 7776 * 4195) ∧
    (59046 * 1017707 < 600917 * 100000 ∧ 600917 * 100000 < 59047 * 1017707) := by
  have h2 := SA3Record.sa3_record_ladder_and_gap
  have h3 := SA3Record.three_tier_world_record_ledger
  exact ⟨⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩, ⟨h3.2.2.1, h3.2.2.2.1⟩⟩

end PalomarChallenge
