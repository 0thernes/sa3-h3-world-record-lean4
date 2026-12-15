import SA3Record

/-!
# Palomar Solution — Pillar 7: Round-3 Sherali-Adams `1616 / 4195` World Record

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarChallenge

open SA3Record

theorem target_all_N_atoms_and_objective :
    (∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y1616 L₁ = y1616 L₂) ∧
    y1616 [] = (D1616 : Int) ∧
    (∀ N : Nat, sumR N (fun i => y1616 [i]) = 1616 * (N : Int)) ∧
    (∀ I J : List Nat, I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      I.length + J.length ≤ 4 → 0 ≤ saAtom y1616 I J) :=
  ⟨y1616_perm, y1616_empty, y1616_sum_all_N, y1616_all_atoms_nonneg_all_N⟩

theorem target_interval6_sa3_feasibility :
    SARoundSymFeasible 3 3 6 D1616 y1616 :=
  y1616_feasible_interval_6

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
    two_ratio_face_unique_ray i j hij hj p₁ q₁ p₂ q₂ x y z hp₁ hq₁ hp₂ hq₂ hx hy hz h₁ h₂

theorem target_record_ladder_and_audit :
    (quadKind1Table.length = 146 ∧ quadKind1Table.all quad1EntryValid = true) ∧
    (952 * 1621 < 624 * 2475 ∧ 624 * 6383 < 2458 * 1621 ∧
     2458 * 4195 < 1616 * 6383 ∧ 1616 * 20165 < 7776 * 4195) ∧
    (59046 * 1017707 < 600917 * 100000 ∧ 600917 * 100000 < 59047 * 1017707) := by
  have h1 := quadKind1Table_well_formed
  have h2 := sa3_record_ladder_and_gap
  have h3 := three_tier_world_record_ledger
  exact ⟨h1, ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩, ⟨h3.2.2.1, h3.2.2.2.1⟩⟩

end PalomarChallenge
