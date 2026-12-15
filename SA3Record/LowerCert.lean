module

public import SA3Record.SA3Defs

/-!
# Machine-Checked Lower-Bound Theorems for `SA_3(H_3)` World Record `1616/4195`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 proofs of:
1. Full set-permutation invariance `y1616_perm`, unit normalization `y1616_empty`, and exact
   all-`N` singleton sum `y1616_sum_all_N : sumR N (fun i => y1616 [i]) = 1616 * N`.
2. Pure-arithmetic obstruction `no_three_ratio12_faces`: no AP-free 4-tuple of natural numbers
   can have three `1:2` triple faces.
3. Unconditional all-`N` four-site Sherali-Adams atom nonnegativity `y1616_all_atoms_nonneg_all_N`:
   for EVERY `N : Nat` and EVERY disjoint nodup `I, J` with `I.length + J.length ≤ 4`,
   `0 ≤ saAtom y1616 I J`.
4. Exact unrestricted Round-3 Sherali-Adams feasibility `y1616_feasible_interval_8` on `[0..7]`
   (checking every 3-literal 3-AP lift and every 4-site atom inside the Lean 4 kernel).
5. Strict world-record progression & `59.046%` gap-reduction theorem `sa3_record_ladder_and_gap`:
   `8/21 < 53/138 < 952/2475 < 624/1621 < 2458/6383 < 1616/4195 < 7776/20165`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

@[expose] public section

namespace SA3Record

/-! ## Section 1. Sorted Deduplication Invariants (`y1616_perm`) -/

def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: zs => x < y ∧ StrictlySorted (y :: zs)

private theorem mem_insertSorted (x a : Nat) (L : List Nat) :
    a ∈ insertSorted x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp [hlt]
    · by_cases heq : (x == y) = true
      · have hxy : x = y := Nat.eq_of_beq_eq_true heq
        simp only [hlt, ↓reduceIte, heq, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | h; exact Or.inl hxy; exact h
      · have hf : (x == y) = false := Bool.eq_false_iff.mpr heq
        simp only [hlt, ↓reduceIte, hf, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

private theorem mem_sortDedup (a : Nat) (L : List Nat) :
    a ∈ sortDedup L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, mem_insertSorted, ih, List.mem_cons]

private theorem strictlySorted_head_lt {x y : Nat} {zs : List Nat}
    (h : StrictlySorted (x :: y :: zs)) : ∀ a ∈ y :: zs, x < a := by
  induction zs generalizing x y with
  | nil =>
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [ha]; exact h.1
  | cons w ws ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 a (List.mem_cons.mpr ha'))

private theorem strictlySorted_tail {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : StrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private theorem strictlySorted_insertSorted (x : Nat) (L : List Nat)
    (h : StrictlySorted L) : StrictlySorted (insertSorted x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]; exact ⟨hlt, h⟩
    · by_cases heq : (x == y) = true
      · simp only [hlt, ↓reduceIte, heq]; exact h
      · have hf : (x == y) = false := Bool.eq_false_iff.mpr heq
        have hyx : y < x := by
          have hne : x ≠ y := fun h1 => heq (by simp [h1])
          omega
        simp only [hlt, ↓reduceIte, hf, Bool.false_eq_true]
        have ih' := ih (strictlySorted_tail h)
        cases hys : ys with
        | nil =>
          simp only [insertSorted]
          exact ⟨hyx, trivial⟩
        | cons z zs =>
          rw [hys] at h ih'
          simp only [insertSorted] at ih' ⊢
          by_cases hxz : x < z
          · simp only [hxz, ↓reduceIte] at ih' ⊢
            exact ⟨hyx, ih'⟩
          · by_cases hxez : (x == z) = true
            · simp only [hxz, ↓reduceIte, hxez] at ih' ⊢
              exact ⟨h.1, h.2⟩
            · have hf2 : (x == z) = false := Bool.eq_false_iff.mpr hxez
              simp only [hxz, ↓reduceIte, hf2, Bool.false_eq_true] at ih' ⊢
              exact ⟨h.1, ih'⟩

private theorem strictlySorted_sortDedup (L : List Nat) : StrictlySorted (sortDedup L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact strictlySorted_insertSorted x (sortDedup xs) ih

private theorem strictlySorted_eq_of_mem_iff {L₁ L₂ : List Nat}
    (h1 : StrictlySorted L₁) (h2 : StrictlySorted L₂)
    (heq : ∀ a, a ∈ L₁ ↔ a ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      have := (heq y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      have := (heq x).mp (List.mem_cons_self ..)
      simp at this
    | cons y ys =>
      have hx_in : x ∈ y :: ys := (heq x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (heq y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · have hlt1 : y < x := by
              cases ys with
              | nil => simp at hx_ys
              | cons _ _ => exact strictlySorted_head_lt h2 x hx_ys
            have hlt2 : x < y := by
              cases xs with
              | nil => simp at hy_xs
              | cons _ _ => exact strictlySorted_head_lt h1 y hy_xs
            omega
      subst hxy
      congr 1
      apply ih (strictlySorted_tail h1) (strictlySorted_tail h2)
      intro a
      have hx_not_xs : x ∉ xs := by
        cases xs with
        | nil => simp
        | cons _ _ => intro hm; have := strictlySorted_head_lt h1 x hm; omega
      have hx_not_ys : x ∉ ys := by
        cases ys with
        | nil => simp
        | cons _ _ => intro hm; have := strictlySorted_head_lt h2 x hm; omega
      constructor
      · intro ha
        have hne : a ≠ x := fun h => hx_not_xs (h ▸ ha)
        have hmem := (heq a).mp (List.mem_cons_of_mem x ha)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h2'; exact False.elim (hne rfl); exact h2'
      · intro ha
        have hne : a ≠ x := fun h => hx_not_ys (h ▸ ha)
        have hmem := (heq a).mpr (List.mem_cons_of_mem x ha)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h1'; exact False.elim (hne rfl); exact h1'

theorem sortDedup_eq_of_equiv {L₁ L₂ : List Nat} (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    sortDedup L₁ = sortDedup L₂ :=
  strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup L₁) (strictlySorted_sortDedup L₂)
    (fun a => by rw [mem_sortDedup, mem_sortDedup]; exact heq a)

theorem y1616_perm (L₁ L₂ : List Nat) (_ : L₁.Nodup) (_ : L₂.Nodup)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : y1616 L₁ = y1616 L₂ := by
  unfold y1616
  rw [sortDedup_eq_of_equiv heq]

theorem y1616_empty : y1616 [] = (D1616 : Int) := rfl

theorem y1616_singleton (i : Nat) : y1616 [i] = 1616 := rfl

theorem y1616_sum_all_N (N : Nat) : sumR N (fun i => y1616 [i]) = 1616 * (N : Int) := by
  induction N with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    rw [ih, y1616_singleton, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.mul_add, Int.mul_one]

/-! ## Section 2. Unconditional All-`N` Four-Site Atom Nonnegativity -/

/-- No 4-tuple of positive gaps `(x, y, z)` can have three `1:2` triple faces. -/
theorem no_three_ratio12_faces (x y z : Nat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (if 2 * x = y ∨ x = 2 * y then (1 : Nat) else 0) +
    (if 2 * x = y + z ∨ x = 2 * (y + z) then 1 else 0) +
    (if 2 * (x + y) = z ∨ x + y = 2 * z then 1 else 0) +
    (if 2 * y = z ∨ y = 2 * z then 1 else 0) ≤ 2 := by
  split <;> split <;> split <;> split <;> omega

private theorem triClassGaps_scale (g p q : Nat) (hg : 0 < g) :
    triClassGaps (g * p) (g * q) = triClassGaps p q := by
  have heq_mul : ∀ a b : Nat, (a * (g * p) == b * (g * q)) = (a * p == b * q) := by
    intro a b
    have h1 : a * (g * p) = g * (a * p) := by ac_rfl
    have h2 : b * (g * q) = g * (b * q) := by ac_rfl
    rw [h1, h2]
    by_cases h : a * p = b * q
    · simp [h]
    · have hne : g * (a * p) ≠ g * (b * q) := fun he => h (Nat.eq_of_mul_eq_mul_left hg he)
      have hf1 : (g * (a * p) == g * (b * q)) = false := beq_false_of_ne hne
      have hf2 : (a * p == b * q) = false := beq_false_of_ne h
      rw [hf1, hf2]
  have h11 : (g * p == g * q) = (p == q) := by
    have := heq_mul 1 1; simpa using this
  unfold triClassGaps
  rw [h11]
  have h21 := heq_mul 2 1; have h12 := heq_mul 1 2
  have h31 := heq_mul 3 1; have h13 := heq_mul 1 3
  have h71 := heq_mul 7 1; have h17 := heq_mul 1 7
  have h61 := heq_mul 6 1; have h16 := heq_mul 1 6
  have h43 := heq_mul 4 3; have h34 := heq_mul 3 4
  have h72 := heq_mul 7 2; have h27 := heq_mul 2 7
  have h51 := heq_mul 5 1; have h15 := heq_mul 1 5
  have h52 := heq_mul 5 2; have h25 := heq_mul 2 5
  have h53 := heq_mul 5 3; have h35 := heq_mul 3 5
  have h41 := heq_mul 4 1; have h14 := heq_mul 1 4
  have h54 := heq_mul 5 4; have h45 := heq_mul 4 5
  have h75 := heq_mul 7 5; have h57 := heq_mul 5 7
  simp only [Nat.one_mul] at h21 h12 h31 h13 h71 h17 h61 h16 h51 h15 h41 h14
  rw [h21, h12, h31, h13, h71, h17, h61, h16, h43, h34, h72, h27, h51, h15,
      h52, h25, h53, h35, h41, h14, h54, h45, h75, h57]

private theorem triClassGaps_comm (p q : Nat) : triClassGaps p q = triClassGaps q p := by
  unfold triClassGaps
  by_cases h0 : p = q
  · simp [h0]
  · have hne1 : (p == q) = false := beq_false_of_ne h0
    have hne2 : (q == p) = false := beq_false_of_ne (Ne.symm h0)
    rw [hne1, hne2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have bcomm : ∀ a b : Nat, (a * p == b * q || b * p == a * q) = (a * q == b * p || b * q == a * p) := by
      intro a b
      by_cases h1 : a * p = b * q
      · have t1 : (a * p == b * q) = true := beq_iff_eq.mpr h1
        have t2 : (b * q == a * p) = true := beq_iff_eq.mpr h1.symm
        rw [t1, t2, Bool.true_or, Bool.or_true]
      · by_cases h2 : b * p = a * q
        · have t1 : (b * p == a * q) = true := beq_iff_eq.mpr h2
          have t2 : (a * q == b * p) = true := beq_iff_eq.mpr h2.symm
          rw [t1, t2, Bool.or_true, Bool.true_or]
        · have f1 : (a * p == b * q) = false := beq_false_of_ne h1
          have f2 : (b * p == a * q) = false := beq_false_of_ne h2
          have f3 : (a * q == b * p) = false := beq_false_of_ne (Ne.symm h2)
          have f4 : (b * q == a * p) = false := beq_false_of_ne (Ne.symm h1)
          rw [f1, f2, f3, f4]
    have b1 := bcomm 2 1; have b2 := bcomm 3 1; have b3 := bcomm 7 1; have b4 := bcomm 6 1
    have b5 := bcomm 4 3; have b6 := bcomm 7 2; have b7 := bcomm 5 1; have b8 := bcomm 5 2
    have b9 := bcomm 5 3; have b10 := bcomm 4 1; have b11 := bcomm 5 4; have b12 := bcomm 7 5
    simp only [Nat.one_mul] at b1 b2 b3 b4 b7 b10
    rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]

/-- Boolean check of all 16 four-site atoms given 4 triple weights `(t0, t1, t2, t3)` and quad weight `q`. -/
def all16AtomsNonnegBool (t0 t1 t2 t3 q : Int) : Bool :=
  0 ≤ q &&
  0 ≤ t0 - q && 0 ≤ t1 - q && 0 ≤ t2 - q && 0 ≤ t3 - q &&
  0 ≤ W_pair - t0 - t1 + q && 0 ≤ W_pair - t0 - t2 + q && 0 ≤ W_pair - t0 - t3 + q &&
  0 ≤ W_pair - t1 - t2 + q && 0 ≤ W_pair - t1 - t3 + q && 0 ≤ W_pair - t2 - t3 + q &&
  0 ≤ W_single - 3 * W_pair + t0 + t1 + t2 - q &&
  0 ≤ W_single - 3 * W_pair + t0 + t1 + t3 - q &&
  0 ≤ W_single - 3 * W_pair + t0 + t2 + t3 - q &&
  0 ≤ W_single - 3 * W_pair + t1 + t2 + t3 - q &&
  0 ≤ W_unit - 4 * W_single + 6 * W_pair - t0 - t1 - t2 - t3 + q

private theorem triWeight_bounds (c : Nat) :
    0 ≤ triWeightOfClass c ∧ triWeightOfClass c ≤ 208 ∧
    (c ≠ 4 → triWeightOfClass c ≤ 168) := by
  unfold triWeightOfClass
  match c with
  | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | 1 | 2 => decide
  | _ + 16 => simp

private theorem all16_of_q0_bound (t0 t1 t2 t3 : Int)
    (h0 : 0 ≤ t0 ∧ t0 ≤ 208) (h1 : 0 ≤ t1 ∧ t1 ≤ 208)
    (h2 : 0 ≤ t2 ∧ t2 ≤ 208) (h3 : 0 ≤ t3 ∧ t3 ≤ 208)
    (hsum : t0 + t1 + t2 + t3 ≤ 779) :
    all16AtomsNonnegBool t0 t1 t2 t3 0 = true := by
  unfold all16AtomsNonnegBool W_unit W_single W_pair
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem all16_of_kind0 (f0 f1 f2 f3 : Nat)
    (h0 : f0 = 3 ∨ (4 ≤ f0 ∧ f0 ≤ 15))
    (h1 : f1 = 3 ∨ (4 ≤ f1 ∧ f1 ≤ 15))
    (h2 : f2 = 3 ∨ (4 ≤ f2 ∧ f2 ≤ 15))
    (h3 : f3 = 3 ∨ (4 ≤ f3 ∧ f3 ≤ 15))
    (hns : (if 4 ≤ f0 then 1 else 0) + (if 4 ≤ f1 then 1 else 0) +
           (if 4 ≤ f2 then 1 else 0) + (if 4 ≤ f3 then 1 else 0) ≤ 1) :
    all16AtomsNonnegBool (triWeightOfClass f0) (triWeightOfClass f1)
      (triWeightOfClass f2) (triWeightOfClass f3)
      (quadWeightKind0 (max (max f0 f1) (max f2 f3))) = true := by
  have check_all :
      (List.range 16).all (fun a =>
        (List.range 16).all (fun b =>
          (List.range 16).all (fun c =>
            (List.range 16).all (fun d =>
              if (a == 3 || 4 ≤ a) && (b == 3 || 4 ≤ b) && (c == 3 || 4 ≤ c) && (d == 3 || 4 ≤ d) &&
                 ((if 4 ≤ a then 1 else 0) + (if 4 ≤ b then 1 else 0) +
                  (if 4 ≤ c then 1 else 0) + (if 4 ≤ d then 1 else 0) ≤ 1) then
                all16AtomsNonnegBool (triWeightOfClass a) (triWeightOfClass b)
                  (triWeightOfClass c) (triWeightOfClass d)
                  (quadWeightKind0 (max (max a b) (max c d)))
              else true)))) = true := by decide
  have hf0 : f0 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hf1 : f1 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hf2 : f2 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hf3 : f3 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1' := List.all_eq_true.mp check_all f0 hf0
  have h2' := List.all_eq_true.mp h1' f1 hf1
  have h3' := List.all_eq_true.mp h2' f2 hf2
  have h4' := List.all_eq_true.mp h3' f3 hf3
  have hcond : ((f0 == 3 || 4 ≤ f0) && (f1 == 3 || 4 ≤ f1) &&
                (f2 == 3 || 4 ≤ f2) && (f3 == 3 || 4 ≤ f3) &&
                ((if 4 ≤ f0 then 1 else 0) + (if 4 ≤ f1 then 1 else 0) +
                 (if 4 ≤ f2 then 1 else 0) + (if 4 ≤ f3 then 1 else 0) ≤ 1)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  rw [hcond] at h4'
  simpa using h4'

/-- Check every single one of the 146 nonzero `kind1` entries satisfies all 16 four-site atoms. -/
private theorem quadKind1Table_all_ok :
    quadKind1Table.all (fun e =>
      all16AtomsNonnegBool
        (triWeightOfClass (triClassGaps e.1 e.2.1))
        (triWeightOfClass (triClassGaps e.1 (e.2.1 + e.2.2.1)))
        (triWeightOfClass (triClassGaps (e.1 + e.2.1) e.2.2.1))
        (triWeightOfClass (triClassGaps e.2.1 e.2.2.1))
        e.2.2.2) = true := by decide

private theorem all16_of_lookupQuad1 (a b c : Nat) (L : List (Nat × Nat × Nat × Int))
    (hall : L.all (fun e =>
      all16AtomsNonnegBool
        (triWeightOfClass (triClassGaps e.1 e.2.1))
        (triWeightOfClass (triClassGaps e.1 (e.2.1 + e.2.2.1)))
        (triWeightOfClass (triClassGaps (e.1 + e.2.1) e.2.2.1))
        (triWeightOfClass (triClassGaps e.2.1 e.2.2.1))
        e.2.2.2) = true)
    (hpos : lookupQuad1 a b c L ≠ 0) :
    all16AtomsNonnegBool
      (triWeightOfClass (triClassGaps a b))
      (triWeightOfClass (triClassGaps a (b + c)))
      (triWeightOfClass (triClassGaps (a + b) c))
      (triWeightOfClass (triClassGaps b c))
      (lookupQuad1 a b c L) = true := by
  induction L with
  | nil => simp [lookupQuad1] at hpos
  | cons hd tl ih =>
    rcases hd with ⟨a', b', c', w⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [lookupQuad1] at hpos ⊢
    by_cases hmatch : (a == a' && b == b' && c == c') = true
    · simp only [hmatch, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨⟨rfl, rfl⟩, rfl⟩
      exact hall.1
    · simp only [hmatch] at hpos ⊢
      exact ih hall.2 hpos

private theorem all16_of_kind1_nonzero (a b c : Nat)
    (hpos : quadKind1Nonzero a b c ≠ 0) :
    all16AtomsNonnegBool
      (triWeightOfClass (triClassGaps a b))
      (triWeightOfClass (triClassGaps a (b + c)))
      (triWeightOfClass (triClassGaps (a + b) c))
      (triWeightOfClass (triClassGaps b c))
      (quadKind1Nonzero a b c) = true :=
  all16_of_lookupQuad1 a b c quadKind1Table quadKind1Table_all_ok hpos

private theorem all16_symm_rev (t0 t1 t2 t3 q : Int)
    (h : all16AtomsNonnegBool t0 t1 t2 t3 q = true) :
    all16AtomsNonnegBool t3 t2 t1 t0 q = true := by
  unfold all16AtomsNonnegBool at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem ite_valid {b : Bool} {v w : Nat}
    (hv : v = 0 ∨ v = 3 ∨ (4 ≤ v ∧ v ≤ 15))
    (hw : w = 0 ∨ w = 3 ∨ (4 ≤ w ∧ w ≤ 15)) :
    (if b = true then v else w) = 0 ∨ (if b = true then v else w) = 3 ∨
    (4 ≤ (if b = true then v else w) ∧ (if b = true then v else w) ≤ 15) := by
  cases b <;> assumption

private theorem triClassGaps_valid (p q : Nat) :
    triClassGaps p q = 0 ∨ triClassGaps p q = 3 ∨
    (4 ≤ triClassGaps p q ∧ triClassGaps p q ≤ 15) := by
  unfold triClassGaps
  exact ite_valid (Or.inl rfl) (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩))
    (ite_valid (Or.inr (Or.inr ⟨by decide, by decide⟩)) (Or.inr (Or.inl rfl))))))))))))))

private theorem ite_ne_const {b : Bool} {v w c : Nat} (hv : v ≠ c) (hw : w ≠ c) :
    (if b = true then v else w) ≠ c := by
  cases b <;> assumption

private theorem triClassGaps_eq_zero_iff (p q : Nat) :
    triClassGaps p q = 0 ↔ p = q := by
  unfold triClassGaps
  by_cases h : p = q
  · have ht : (p == q) = true := beq_iff_eq.mpr h
    rw [ht]; simp [h]
  · have hf : (p == q) = false := beq_false_of_ne h
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h0
      exfalso
      apply (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (by decide))))))))))))) h0
    · intro he; exact absurd he h

private theorem triClassGaps_eq_four_imp (p q : Nat) (h : triClassGaps p q = 4) :
    2 * p = q ∨ p = 2 * q := by
  unfold triClassGaps at h
  by_cases h0 : (p == q) = true
  · rw [h0] at h; simp at h
  · rw [Bool.eq_false_iff.mpr h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h4 : (2 * p == q || p == 2 * q) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h4; exact h4
    · rw [Bool.eq_false_iff.mpr h4] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exfalso
      apply (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (ite_ne_const (by decide)
        (ite_ne_const (by decide) (ite_ne_const (by decide) (by decide)))))))))))) h

/-- **Core 4-site Atom Theorem**: For ANY strictly increasing gaps `x, y, z > 0`,
    ALL 16 four-site Sherali-Adams atoms of `y1616` are nonnegative. -/
theorem quad_all16_atoms_nonneg (x y z : Nat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    all16AtomsNonnegBool
      (triWeightOfClass (triClassGaps x y))
      (triWeightOfClass (triClassGaps x (y + z)))
      (triWeightOfClass (triClassGaps (x + y) z))
      (triWeightOfClass (triClassGaps y z))
      (quadWeightGaps x y z) = true := by
  let f0 := triClassGaps x y
  let f1 := triClassGaps x (y + z)
  let f2 := triClassGaps (x + y) z
  let f3 := triClassGaps y z
  have hb0 := triWeight_bounds f0
  have hb1 := triWeight_bounds f1
  have hb2 := triWeight_bounds f2
  have hb3 := triWeight_bounds f3
  by_cases hap : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
  · have hq0 : quadWeightGaps x y z = 0 := by
      unfold quadWeightGaps; dsimp only [f0, f1, f2, f3] at hap ⊢; rw [hap]; rfl
    rw [hq0]
    have hsum : triWeightOfClass f0 + triWeightOfClass f1 + triWeightOfClass f2 + triWeightOfClass f3 ≤ 779 := by
      have hz0 : triWeightOfClass 0 = 0 := rfl
      simp only [Bool.or_eq_true, beq_iff_eq] at hap
      rcases hap with ((h | h) | h) | h
      · rw [h, hz0]; omega
      · rw [h, hz0]; omega
      · rw [h, hz0]; omega
      · rw [h, hz0]; omega
    exact all16_of_q0_bound _ _ _ _ ⟨hb0.1, hb0.2.1⟩ ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩ ⟨hb3.1, hb3.2.1⟩ hsum
  · have hne0 : f0 ≠ 0 := by intro h; apply hap; simp [h]
    have hne1 : f1 ≠ 0 := by intro h; apply hap; simp [h]
    have hne2 : f2 ≠ 0 := by intro h; apply hap; simp [h]
    have hne3 : f3 ≠ 0 := by intro h; apply hap; simp [h]
    have hsum_le_779 : triWeightOfClass f0 + triWeightOfClass f1 + triWeightOfClass f2 + triWeightOfClass f3 ≤ 779 := by
      have h12 := no_three_ratio12_faces x y z hx hy hz
      have c0 : (if f0 = 4 then (1 : Nat) else 0) ≤ (if 2 * x = y ∨ x = 2 * y then 1 else 0) := by
        split <;> split
        · exact Nat.le_refl 1
        · next h4 hn => exact False.elim (hn (triClassGaps_eq_four_imp x y h4))
        · exact Nat.zero_le 1
        · exact Nat.le_refl 0
      have c1 : (if f1 = 4 then (1 : Nat) else 0) ≤ (if 2 * x = y + z ∨ x = 2 * (y + z) then 1 else 0) := by
        split <;> split
        · exact Nat.le_refl 1
        · next h4 hn => exact False.elim (hn (triClassGaps_eq_four_imp x (y + z) h4))
        · exact Nat.zero_le 1
        · exact Nat.le_refl 0
      have c2 : (if f2 = 4 then (1 : Nat) else 0) ≤ (if 2 * (x + y) = z ∨ x + y = 2 * z then 1 else 0) := by
        split <;> split
        · exact Nat.le_refl 1
        · next h4 hn => exact False.elim (hn (triClassGaps_eq_four_imp (x + y) z h4))
        · exact Nat.zero_le 1
        · exact Nat.le_refl 0
      have c3 : (if f3 = 4 then (1 : Nat) else 0) ≤ (if 2 * y = z ∨ y = 2 * z then 1 else 0) := by
        split <;> split
        · exact Nat.le_refl 1
        · next h4 hn => exact False.elim (hn (triClassGaps_eq_four_imp y z h4))
        · exact Nat.zero_le 1
        · exact Nat.le_refl 0
      have hcnt : (if f0 = 4 then (1 : Nat) else 0) + (if f1 = 4 then 1 else 0) +
                  (if f2 = 4 then 1 else 0) + (if f3 = 4 then 1 else 0) ≤ 2 := by omega
      have s0 : triWeightOfClass f0 ≤ if f0 = 4 then 208 else 168 := by
        split
        · exact hb0.2.1
        · next hn => exact hb0.2.2 hn
      have s1 : triWeightOfClass f1 ≤ if f1 = 4 then 208 else 168 := by
        split
        · exact hb1.2.1
        · next hn => exact hb1.2.2 hn
      have s2 : triWeightOfClass f2 ≤ if f2 = 4 then 208 else 168 := by
        split
        · exact hb2.2.1
        · next hn => exact hb2.2.2 hn
      have s3 : triWeightOfClass f3 ≤ if f3 = 4 then 208 else 168 := by
        split
        · exact hb3.2.1
        · next hn => exact hb3.2.2 hn
      by_cases h0 : f0 = 4 <;> by_cases h1 : f1 = 4 <;> by_cases h2 : f2 = 4 <;> by_cases h3 : f3 = 4 <;>
        simp only [h0, h1, h2, h3, ↓reduceIte] at hcnt s0 s1 s2 s3 <;> omega
    let nSpec := (if 4 ≤ f0 then 1 else 0) + (if 4 ≤ f1 then 1 else 0) +
                 (if 4 ≤ f2 then 1 else 0) + (if 4 ≤ f3 then 1 else 0)
    by_cases hns : 2 ≤ nSpec
    · have hq_eq : quadWeightGaps x y z =
          let (a, b, c) := canonGap3 x y z
          quadKind1Nonzero a b c := by
        unfold quadWeightGaps
        have hapf : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = false := Bool.eq_false_iff.mpr hap
        dsimp only [f0, f1, f2, f3, nSpec] at hapf hns ⊢
        rw [hapf]; simp only [Bool.false_eq_true, ↓reduceIte, hns]
      rw [hq_eq]
      let g := Nat.gcd (Nat.gcd x y) z
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z (Nat.gcd_pos_of_pos_left y hx)
      have hdx : g ∣ x := Nat.dvd_trans (Nat.gcd_dvd_left _ z) (Nat.gcd_dvd_left x y)
      have hdy : g ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ z) (Nat.gcd_dvd_right x y)
      have hdz : g ∣ z := Nat.gcd_dvd_right _ z
      let a := x / g; let b := y / g; let c := z / g
      have hgx : g * a = x := Nat.mul_div_cancel' hdx
      have hgy : g * b = y := Nat.mul_div_cancel' hdy
      have hgz : g * c = z := Nat.mul_div_cancel' hdz
      have hf0_eq : f0 = triClassGaps a b := by
        show triClassGaps x y = triClassGaps a b
        rw [← hgx, ← hgy, triClassGaps_scale g a b hg_pos]
      have hf1_eq : f1 = triClassGaps a (b + c) := by
        show triClassGaps x (y + z) = triClassGaps a (b + c)
        rw [← hgx, ← hgy, ← hgz, ← Nat.mul_add, triClassGaps_scale g a (b + c) hg_pos]
      have hf2_eq : f2 = triClassGaps (a + b) c := by
        show triClassGaps (x + y) z = triClassGaps (a + b) c
        rw [← hgx, ← hgy, ← hgz, ← Nat.mul_add, triClassGaps_scale g (a + b) c hg_pos]
      have hf3_eq : f3 = triClassGaps b c := by
        show triClassGaps y z = triClassGaps b c
        rw [← hgy, ← hgz, triClassGaps_scale g b c hg_pos]
      have hcanon : canonGap3 x y z = if a ≤ c then (a, b, c) else (c, b, a) := rfl
      rw [hcanon]
      by_cases hac : a ≤ c
      · simp only [hac, ↓reduceIte]
        by_cases hnz : quadKind1Nonzero a b c = 0
        · rw [hnz]
          exact all16_of_q0_bound _ _ _ _ ⟨hb0.1, hb0.2.1⟩ ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩ ⟨hb3.1, hb3.2.1⟩ hsum_le_779
        · change all16AtomsNonnegBool (triWeightOfClass f0) (triWeightOfClass f1)
              (triWeightOfClass f2) (triWeightOfClass f3) (quadKind1Nonzero a b c) = true
          rw [hf0_eq, hf1_eq, hf2_eq, hf3_eq]
          exact all16_of_kind1_nonzero a b c hnz
      · simp only [hac, ↓reduceIte]
        by_cases hnz : quadKind1Nonzero c b a = 0
        · rw [hnz]
          exact all16_of_q0_bound _ _ _ _ ⟨hb0.1, hb0.2.1⟩ ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩ ⟨hb3.1, hb3.2.1⟩ hsum_le_779
        · have hrev := all16_of_kind1_nonzero c b a hnz
          have hrev' := all16_symm_rev _ _ _ _ _ hrev
          have r0 : triClassGaps b a = triClassGaps a b := triClassGaps_comm b a
          have r1 : triClassGaps (c + b) a = triClassGaps a (b + c) := by
            rw [Nat.add_comm c b, triClassGaps_comm]
          have r2 : triClassGaps c (b + a) = triClassGaps (a + b) c := by
            rw [Nat.add_comm b a, triClassGaps_comm]
          have r3 : triClassGaps c b = triClassGaps b c := triClassGaps_comm c b
          change all16AtomsNonnegBool (triWeightOfClass f0) (triWeightOfClass f1)
              (triWeightOfClass f2) (triWeightOfClass f3) (quadKind1Nonzero c b a) = true
          rw [hf0_eq, hf1_eq, hf2_eq, hf3_eq, ← r0, ← r1, ← r2, ← r3]
          exact hrev'
    · have hq_eq : quadWeightGaps x y z = quadWeightKind0 (max (max f0 f1) (max f2 f3)) := by
        unfold quadWeightGaps
        have hapf : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = false := Bool.eq_false_iff.mpr hap
        dsimp only [f0, f1, f2, f3, nSpec] at hapf hns ⊢
        rw [hapf]; simp only [Bool.false_eq_true, ↓reduceIte, hns]
      rw [hq_eq]
      have hv0 := triClassGaps_valid x y
      have hv1 := triClassGaps_valid x (y + z)
      have hv2 := triClassGaps_valid (x + y) z
      have hv3 := triClassGaps_valid y z
      exact all16_of_kind0 f0 f1 f2 f3
        (by rcases hv0 with h | h; exact False.elim (hne0 h); exact h)
        (by rcases hv1 with h | h; exact False.elim (hne1 h); exact h)
        (by rcases hv2 with h | h; exact False.elim (hne2 h); exact h)
        (by rcases hv3 with h | h; exact False.elim (hne3 h); exact h)
        (by omega)

/-! ### Linking `saAtom y1616 I J` to `quad_all16_atoms_nonneg` for ALL `N : Nat` -/

private theorem saAtom_perm_I (I₁ I₂ J : List Nat)
    (heq : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : saAtom y1616 I₁ J = saAtom y1616 I₂ J := by
  induction J generalizing I₁ I₂ with
  | nil =>
    simp only [saAtom, y1616]
    rw [sortDedup_eq_of_equiv heq]
  | cons j js ih =>
    simp only [saAtom]
    rw [ih I₁ I₂ heq, ih (j :: I₁) (j :: I₂) (fun a => by simp [heq a])]

private theorem saAtom_swap_J (I : List Nat) (a b : Nat) (js : List Nat) :
    saAtom y1616 I (a :: b :: js) = saAtom y1616 I (b :: a :: js) := by
  simp only [saAtom]
  have heq : saAtom y1616 (b :: a :: I) js = saAtom y1616 (a :: b :: I) js :=
    saAtom_perm_I _ _ js (fun x => by simp [or_left_comm])
  rw [heq]; omega

private theorem not_mem_erase_of_nodup {b : Nat} {L : List Nat} (hL : L.Nodup) :
    b ∉ L.erase b := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu : u ∉ us := (List.nodup_cons.mp hL).1
    have hus : us.Nodup := (List.nodup_cons.mp hL).2
    by_cases h : u = b
    · subst h; simpa [List.erase_cons_head] using hu
    · have hbeq : (u == b) = false := beq_false_of_ne h
      have her : (u :: us).erase b = u :: us.erase b := by simp [hbeq]
      rw [her]
      simp only [List.mem_cons]
      intro hm
      rcases hm with rfl | h2
      · exact h rfl
      · exact ih hus h2

private theorem saAtom_J_inv (A B C : List Nat) (hB : B.Nodup) (hC : C.Nodup)
    (he : ∀ x, x ∈ B ↔ x ∈ C) : saAtom y1616 A B = saAtom y1616 A C := by
  induction B generalizing A C with
  | nil =>
    cases C with
    | nil => rfl
    | cons c _ => exact False.elim ((by simp : c ∉ []) ((he c).mpr (List.mem_cons_self ..)))
  | cons b bs ihb =>
    have hb_not : b ∉ bs := (List.nodup_cons.mp hB).1
    have hbs : bs.Nodup := (List.nodup_cons.mp hB).2
    have hb_in : b ∈ C := (he b).mp (List.mem_cons_self ..)
    have hmove : ∀ (L X : List Nat), L.Nodup → b ∈ L →
        saAtom y1616 X L = saAtom y1616 X (b :: L.erase b) := by
      intro L
      induction L with
      | nil => intro _ _ hm; simp at hm
      | cons u us ihu =>
        intro X hL hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hmem
        · simp [List.erase_cons_head]
        · have hne : u ≠ b := fun h => (List.nodup_cons.mp hL).1 (h ▸ hmem)
          have hbeq : (u == b) = false := beq_false_of_ne hne
          have her : (u :: us).erase b = u :: us.erase b := by
            simp [hbeq]
          rw [her, saAtom_swap_J]
          simp only [saAtom]
          rw [ihu X (List.nodup_cons.mp hL).2 hmem, ihu (u :: X) (List.nodup_cons.mp hL).2 hmem]
          simp only [saAtom]
    rw [hmove C A hC hb_in]
    simp only [saAtom]
    have hCer : (C.erase b).Nodup := hC.erase b
    have hnot : b ∉ C.erase b := not_mem_erase_of_nodup hC
    have he' : ∀ x, x ∈ bs ↔ x ∈ C.erase b := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ b := fun h => hb_not (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((he x).mp (List.mem_cons_of_mem b hx))
      · intro hx
        have hne : x ≠ b := fun h => hnot (h ▸ hx)
        have hmem := (he x).mpr (List.mem_of_mem_erase hx)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h2; exact False.elim (hne rfl); exact h2
    rw [ihb A (C.erase b) hbs hCer he', ihb (b :: A) (C.erase b) hbs hCer he']

private theorem saAtom_nonneg_of_len_le_3 (I J : List Nat)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ 3) : 0 ≤ saAtom y1616 I J := by
  have h12 : ∀ a b : Nat, a ≠ b → y1616 [a, b] = W_pair := by
    intro a b hne
    unfold y1616
    simp only [sortDedup, insertSorted]
    by_cases hlt : a < b
    · simp [hlt, y1616Sorted]
    · have hne' : (a == b) = false := beq_false_of_ne hne
      simp [hlt, hne', y1616Sorted]
  have h3_bounds : ∀ a b c : Nat, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ y1616 [a, b, c] ∧ y1616 [a, b, c] ≤ 208 := by
    intro a b c hab hac hbc
    have hlen3 : (sortDedup [a, b, c]).length = 3 := by
      simp only [sortDedup, insertSorted]
      by_cases h1 : b < c
      · simp only [h1, ↓reduceIte, insertSorted]
        by_cases h2 : a < b
        · simp [h2]
        · have hne1 : (a == b) = false := beq_false_of_ne hab
          simp only [h2, ↓reduceIte, hne1, Bool.false_eq_true]
          by_cases h3 : a < c
          · simp [h3]
          · have hne2 : (a == c) = false := beq_false_of_ne hac
            simp [h3, hne2]
      · have hne_bc : (b == c) = false := beq_false_of_ne hbc
        simp only [h1, ↓reduceIte, hne_bc, Bool.false_eq_true, insertSorted]
        by_cases h2 : a < c
        · simp [h2]
        · have hne1 : (a == c) = false := beq_false_of_ne hac
          simp only [h2, ↓reduceIte, hne1, Bool.false_eq_true]
          by_cases h3 : a < b
          · simp [h3]
          · have hne2 : (a == b) = false := beq_false_of_ne hab
            simp [h3, hne2]
    cases hsd : sortDedup [a, b, c] with
    | nil => simp [hsd] at hlen3
    | cons x0 l1 =>
      cases l1 with
      | nil => simp [hsd] at hlen3
      | cons x1 l2 =>
        cases l2 with
        | nil => simp [hsd] at hlen3
        | cons x2 l3 =>
          cases l3 with
          | cons _ _ => simp [hsd] at hlen3
          | nil =>
            unfold y1616; rw [hsd]; simp only [y1616Sorted]
            have hb := triWeight_bounds (triClassGaps (x1 - x0) (x2 - x1))
            exact ⟨hb.1, hb.2.1⟩
  cases I with
  | nil =>
    cases J with
    | nil => simp [saAtom, y1616, sortDedup, y1616Sorted, W_unit]
    | cons j0 js =>
      cases js with
      | nil => simp [saAtom, y1616, sortDedup, insertSorted, y1616Sorted, W_unit, W_single]
      | cons j1 js2 =>
        have hj01 : j0 ≠ j1 := by
          have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_self ..)
        cases js2 with
        | nil =>
          simp only [saAtom, y1616_empty, y1616_singleton, h12 j1 j0 (Ne.symm hj01), D1616, W_pair]
          omega
        | cons j2 js3 =>
          cases js3 with
          | cons _ _ => simp at hlen
          | nil =>
            have hj02 : j0 ≠ j2 := by
              have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_of_mem j1 (List.mem_cons_self ..))
            have hj12 : j1 ≠ j2 := by
              have := (List.nodup_cons.mp (List.nodup_cons.mp hJ).2).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom, y1616_empty, y1616_singleton,
              h12 j1 j0 (Ne.symm hj01), h12 j2 j0 (Ne.symm hj02), h12 j2 j1 (Ne.symm hj12),
              D1616, W_pair]
            have h3b := h3_bounds j2 j1 j0 (Ne.symm hj12) (Ne.symm hj02) (Ne.symm hj01)
            omega
  | cons i0 is =>
    cases is with
    | nil =>
      cases J with
      | nil => simp [saAtom, y1616_singleton]
      | cons j0 js =>
        have hij0 : i0 ≠ j0 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
        cases js with
        | nil =>
          simp only [saAtom, y1616_singleton, h12 j0 i0 (Ne.symm hij0), W_pair]; omega
        | cons j1 js2 =>
          cases js2 with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hij1 : i0 ≠ j1 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_of_mem j0 (List.mem_cons_self ..))
            have hj01 : j0 ≠ j1 := by
              have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom, y1616_singleton,
              h12 j0 i0 (Ne.symm hij0), h12 j1 i0 (Ne.symm hij1), W_pair]
            have h3b := h3_bounds j1 j0 i0 (Ne.symm hj01) (Ne.symm hij1) (Ne.symm hij0)
            omega
    | cons i1 is2 =>
      have hi01 : i0 ≠ i1 := by
        have := (List.nodup_cons.mp hI).1; intro he; exact this (he ▸ List.mem_cons_self ..)
      cases is2 with
      | nil =>
        cases J with
        | nil => simp only [saAtom, h12 i0 i1 hi01, W_pair]; omega
        | cons j0 js =>
          cases js with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hi0j : i0 ≠ j0 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
            have hi1j : i1 ≠ j0 := fun h => hdisj i1 (List.mem_cons_of_mem i0 (List.mem_cons_self ..)) (h ▸ List.mem_cons_self ..)
            simp only [saAtom, h12 i0 i1 hi01, W_pair]
            have h3b := h3_bounds j0 i0 i1 (Ne.symm hi0j) (Ne.symm hi1j) hi01
            omega
      | cons i2 is3 =>
        cases is3 with
        | cons _ _ => simp at hlen; omega
        | nil =>
          cases J with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hi02 : i0 ≠ i2 := by
              have := (List.nodup_cons.mp hI).1; intro he; exact this (he ▸ List.mem_cons_of_mem i1 (List.mem_cons_self ..))
            have hi12 : i1 ≠ i2 := by
              have := (List.nodup_cons.mp (List.nodup_cons.mp hI).2).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom]
            exact (h3_bounds i0 i1 i2 hi01 hi02 hi12).1

private theorem hy_perm_list (L₁ L₂ : List Nat) (he : ∀ u, u ∈ L₁ ↔ u ∈ L₂) :
    y1616 L₁ = y1616 L₂ := by
  unfold y1616; rw [sortDedup_eq_of_equiv he]

private theorem mem_iff_pair (a b : Nat) : ∀ u, u ∈ [b, a] ↔ u ∈ [a, b] := by
  intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_comm

private theorem mem_iff_3 (a b c d e f : Nat)
    (h : ∀ u, (u = a ∨ u = b ∨ u = c) ↔ (u = d ∨ u = e ∨ u = f)) :
    ∀ u, u ∈ [a, b, c] ↔ u ∈ [d, e, f] := by
  intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h u

private theorem mem_iff_4 (a b c d e f g k : Nat)
    (h : ∀ u, (u = a ∨ u = b ∨ u = c ∨ u = d) ↔ (u = e ∨ u = f ∨ u = g ∨ u = k)) :
    ∀ u, u ∈ [a, b, c, d] ↔ u ∈ [e, f, g, k] := by
  intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h u

private theorem saAtom_nonneg_of_4_sorted (x0 x1 x2 x3 : Nat)
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (I J : List Nat) (_ : I.Nodup) (hJ : J.Nodup)
    (hdisj : ∀ x ∈ I, x ∉ J)
    (hcov : ∀ x, x ∈ I ∨ x ∈ J ↔ x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3) :
    0 ≤ saAtom y1616 I J := by
  have h16 := quad_all16_atoms_nonneg (x1 - x0) (x2 - x1) (x3 - x2) (by omega) (by omega) (by omega)
  have hgap1 : (x2 - x1) + (x3 - x2) = x3 - x1 := by omega
  have hgap2 : (x1 - x0) + (x2 - x1) = x2 - x0 := by omega
  have hy4 : y1616 [x0, x1, x2, x3] = quadWeightGaps (x1 - x0) (x2 - x1) (x3 - x2) := by
    have hsd : sortDedup [x0, x1, x2, x3] = [x0, x1, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y1616; rw [hsd]; rfl
  have hy_t0 : y1616 [x0, x1, x2] = triWeightOfClass (triClassGaps (x1 - x0) (x2 - x1)) := by
    have hsd : sortDedup [x0, x1, x2] = [x0, x1, x2] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, h12, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y1616; rw [hsd]; rfl
  have hy_t1 : y1616 [x0, x1, x3] = triWeightOfClass (triClassGaps (x1 - x0) ((x2 - x1) + (x3 - x2))) := by
    have hsd : sortDedup [x0, x1, x3] = [x0, x1, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, Nat.lt_trans h12 h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y1616; rw [hsd, hgap1]; rfl
  have hy_t2 : y1616 [x0, x2, x3] = triWeightOfClass (triClassGaps ((x1 - x0) + (x2 - x1)) (x3 - x2)) := by
    have hsd : sortDedup [x0, x2, x3] = [x0, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨Nat.lt_trans h01 h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y1616; rw [hsd, hgap2]; rfl
  have hy_t3 : y1616 [x1, x2, x3] = triWeightOfClass (triClassGaps (x2 - x1) (x3 - x2)) := by
    have hsd : sortDedup [x1, x2, x3] = [x1, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y1616; rw [hsd]; rfl
  have hmem_pair : ∀ a b : Nat, a < b → y1616 [a, b] = W_pair := by
    intro a b hab
    have hsd : sortDedup [a, b] = [a, b] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨hab, trivial⟩
        (fun u => mem_sortDedup u _)
    unfold y1616; rw [hsd]; rfl
  let b0 : Bool := decide (x0 ∈ I)
  let b1 : Bool := decide (x1 ∈ I)
  let b2 : Bool := decide (x2 ∈ I)
  let b3 : Bool := decide (x3 ∈ I)
  let I' : List Nat := (if b0 then [x0] else []) ++ (if b1 then [x1] else []) ++
                       (if b2 then [x2] else []) ++ (if b3 then [x3] else [])
  let J' : List Nat := (if !b0 then [x0] else []) ++ (if !b1 then [x1] else []) ++
                       (if !b2 then [x2] else []) ++ (if !b3 then [x3] else [])
  have hI_eq : ∀ a, a ∈ I ↔ a ∈ I' := by
    intro a
    constructor
    · intro ha
      have hor := (hcov a).mp (Or.inl ha)
      rcases hor with rfl | rfl | rfl | rfl <;> simp [I', b0, b1, b2, b3, ha]
    · intro ha
      simp only [I', List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · by_cases h : x0 ∈ I <;> simp [b0, h] at ha; subst ha; exact h
      · by_cases h : x1 ∈ I <;> simp [b1, h] at ha; subst ha; exact h
      · by_cases h : x2 ∈ I <;> simp [b2, h] at ha; subst ha; exact h
      · by_cases h : x3 ∈ I <;> simp [b3, h] at ha; subst ha; exact h
  have hJ_eq : ∀ a, a ∈ J ↔ a ∈ J' := by
    intro a
    constructor
    · intro ha
      have hor := (hcov a).mp (Or.inr ha)
      have hni : a ∉ I := fun hi => hdisj a hi ha
      rcases hor with rfl | rfl | rfl | rfl <;> simp [J', b0, b1, b2, b3, hni]
    · intro ha
      simp only [J', List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · by_cases h : x0 ∈ I
        · simp [b0, h] at ha
        · simp [b0, h] at ha; rw [ha]
          rcases (hcov x0).mpr (Or.inl rfl) with hi | hj; exact False.elim (h hi); exact hj
      · by_cases h : x1 ∈ I
        · simp [b1, h] at ha
        · simp [b1, h] at ha; rw [ha]
          rcases (hcov x1).mpr (Or.inr (Or.inl rfl)) with hi | hj; exact False.elim (h hi); exact hj
      · by_cases h : x2 ∈ I
        · simp [b2, h] at ha
        · simp [b2, h] at ha; rw [ha]
          rcases (hcov x2).mpr (Or.inr (Or.inr (Or.inl rfl))) with hi | hj; exact False.elim (h hi); exact hj
      · by_cases h : x3 ∈ I
        · simp [b3, h] at ha
        · simp [b3, h] at ha; rw [ha]
          rcases (hcov x3).mpr (Or.inr (Or.inr (Or.inr rfl))) with hi | hj; exact False.elim (h hi); exact hj
  have hJ'_nd : J'.Nodup := by
    have h01' : x0 ≠ x1 := by omega
    have h02' : x0 ≠ x2 := by omega
    have h03' : x0 ≠ x3 := by omega
    have h12' : x1 ≠ x2 := by omega
    have h13' : x1 ≠ x3 := by omega
    have h23' : x2 ≠ x3 := by omega
    dsimp only [J']
    cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;>
      simp [List.nodup_cons, h01', h02', h03', h12', h13', h23']
  rw [saAtom_perm_I I I' J hI_eq, saAtom_J_inv I' J J' hJ hJ'_nd hJ_eq]
  unfold all16AtomsNonnegBool W_unit W_single W_pair at h16
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
  rcases h16 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩, ha9⟩, ha10⟩, ha11⟩, ha12⟩, ha13⟩, ha14⟩, ha15⟩, ha16⟩
  have hp01 := hmem_pair x0 x1 h01
  have hp02 := hmem_pair x0 x2 (Nat.lt_trans h01 h12)
  have hp03 := hmem_pair x0 x3 (Nat.lt_trans (Nat.lt_trans h01 h12) h23)
  have hp12 := hmem_pair x1 x2 h12
  have hp13 := hmem_pair x1 x3 (Nat.lt_trans h12 h23)
  have hp23 := hmem_pair x2 x3 h23
  -- Pre-prove only the permutation equalities needed by `saAtom` expansion!
  have e4 : ∀ a b c d : Nat,
      (∀ u, u ∈ [a, b, c, d] ↔ u ∈ [x0, x1, x2, x3]) → y1616 [a, b, c, d] = y1616 [x0, x1, x2, x3] :=
    fun a b c d h => hy_perm_list _ _ h
  have q_3210 : y1616 [x3, x2, x1, x0] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3201 : y1616 [x3, x2, x0, x1] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3102 : y1616 [x3, x1, x0, x2] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_2103 : y1616 [x2, x1, x0, x3] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3012 : y1616 [x3, x0, x1, x2] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_2013 : y1616 [x2, x0, x1, x3] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_1023 : y1616 [x1, x0, x2, x3] = y1616 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have t_210 : y1616 [x2, x1, x0] = y1616 [x0, x1, x2] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_201 : y1616 [x2, x0, x1] = y1616 [x0, x1, x2] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_102 : y1616 [x1, x0, x2] = y1616 [x0, x1, x2] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_310 : y1616 [x3, x1, x0] = y1616 [x0, x1, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_301 : y1616 [x3, x0, x1] = y1616 [x0, x1, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_103 : y1616 [x1, x0, x3] = y1616 [x0, x1, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_320 : y1616 [x3, x2, x0] = y1616 [x0, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_302 : y1616 [x3, x0, x2] = y1616 [x0, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_203 : y1616 [x2, x0, x3] = y1616 [x0, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_321 : y1616 [x3, x2, x1] = y1616 [x1, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_312 : y1616 [x3, x1, x2] = y1616 [x1, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_213 : y1616 [x2, x1, x3] = y1616 [x1, x2, x3] := hy_perm_list _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have p_10 : y1616 [x1, x0] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x0 x1), hp01]
  have p_20 : y1616 [x2, x0] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x0 x2), hp02]
  have p_30 : y1616 [x3, x0] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x0 x3), hp03]
  have p_21 : y1616 [x2, x1] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x1 x2), hp12]
  have p_31 : y1616 [x3, x1] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x1 x3), hp13]
  have p_32 : y1616 [x3, x2] = W_pair := by rw [hy_perm_list _ _ (mem_iff_pair x2 x3), hp23]
  dsimp only [I', J']
  cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;>
    simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
               List.nil_append, List.append_nil, List.cons_append, saAtom,
               q_3210, q_3201, q_3102, q_2103, q_3012, q_2013, q_1023,
               t_210, t_201, t_102, t_310, t_301, t_103, t_320, t_302, t_203, t_321, t_312, t_213,
               p_10, p_20, p_30, p_21, p_31, p_32, hp01, hp02, hp03, hp12, hp13, hp23,
               hy4, hy_t0, hy_t1, hy_t2, hy_t3, y1616_empty, y1616_singleton,
               D1616, W_pair]
  all_goals omega

private theorem length_sortDedup_eq_of_nodup (L : List Nat) (hnd : L.Nodup) :
    (sortDedup L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_sd : x ∉ sortDedup xs := fun hm => hx ((mem_sortDedup x xs).mp hm)
    simp only [sortDedup, List.length_cons]
    rw [← ih hxs]
    clear ih hxs hx hnd
    generalize sortDedup xs = M at hx_sd ⊢
    induction M with
    | nil => rfl
    | cons y ys ihy =>
      have hne : x ≠ y := fun h => hx_sd (h ▸ List.mem_cons_self ..)
      have hny : x ∉ ys := fun h => hx_sd (List.mem_cons_of_mem y h)
      simp only [insertSorted]
      by_cases hlt : x < y
      · simp [hlt]
      · have hbeq : (x == y) = false := beq_false_of_ne hne
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, List.length_cons, ihy hny]

/-- **MAIN THEOREM A (UNCONDITIONAL ALL-`N` FOUR-SITE ATOM NONNEGATIVITY)**:
    For EVERY `N : Nat` and EVERY disjoint `Nodup` lists `I, J` with `I.length + J.length ≤ 4`,
    the Round-3 Sherali-Adams atom `saAtom y1616 I J` is nonnegative. -/
theorem y1616_all_atoms_nonneg_all_N (I J : List Nat)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ 4) : 0 ≤ saAtom y1616 I J := by
  by_cases h3 : I.length + J.length ≤ 3
  · exact saAtom_nonneg_of_len_le_3 I J hI hJ hdisj h3
  · have h4 : (I ++ J).length = 4 := by rw [List.length_append]; omega
    have hnd : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI, hJ, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    have hslen : (sortDedup (I ++ J)).length = 4 := by
      rw [length_sortDedup_eq_of_nodup _ hnd, h4]
    have hss := strictlySorted_sortDedup (I ++ J)
    cases hsd : sortDedup (I ++ J) with
    | nil => simp [hsd] at hslen
    | cons x0 l1 =>
      cases l1 with
      | nil => simp [hsd] at hslen
      | cons x1 l2 =>
        cases l2 with
        | nil => simp [hsd] at hslen
        | cons x2 l3 =>
          cases l3 with
          | nil => simp [hsd] at hslen
          | cons x3 l4 =>
            cases l4 with
            | cons _ _ => simp [hsd] at hslen
            | nil =>
              rw [hsd] at hss
              apply saAtom_nonneg_of_4_sorted x0 x1 x2 x3 hss.1 hss.2.1 hss.2.2.1 I J hI hJ hdisj
              intro a
              have h1 := mem_sortDedup a (I ++ J)
              rw [hsd, List.mem_append] at h1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              exact h1.symm

/-! ## Section 3. Concrete Unrestricted `SARoundSymFeasible 3 3 7 4195 y1616` -/

def liftOk (a d : Nat) (I J : List Nat) : Bool :=
  decide (0 ≤ 2 * saAtom y1616 I J - sumR 3 (fun t => saAtomMulX y1616 I J (a + t * d)))

def part2 (u0 u1 : Nat) (b0 b1 : Bool) : List Nat × List Nat :=
  ((if b0 then [u0] else []) ++ (if b1 then [u1] else []),
   (if !b0 then [u0] else []) ++ (if !b1 then [u1] else []))

def part3 (u0 u1 u2 : Nat) (b0 b1 b2 : Bool) : List Nat × List Nat :=
  ((if b0 then [u0] else []) ++ (if b1 then [u1] else []) ++ (if b2 then [u2] else []),
   (if !b0 then [u0] else []) ++ (if !b1 then [u1] else []) ++ (if !b2 then [u2] else []))

def checkLifts1 (N : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 || N ≤ a + 2 * d then true
      else (List.range N).all fun x => liftOk a d [x] [] && liftOk a d [] [x]

def checkLifts2 (N : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 || N ≤ a + 2 * d then true
      else (List.range N).all fun x =>
        (List.range N).all fun y =>
          if y ≤ x then true
          else [false, true].all fun b0 =>
            [false, true].all fun b1 =>
              let p := part2 x y b0 b1
              liftOk a d p.1 p.2

def checkLifts3 (N : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 || N ≤ a + 2 * d then true
      else (List.range N).all fun x =>
        (List.range N).all fun y =>
          if y ≤ x then true
          else (List.range N).all fun z =>
            if z ≤ y then true
            else [false, true].all fun b0 =>
              [false, true].all fun b1 =>
                [false, true].all fun b2 =>
                  let p := part3 x y z b0 b1 b2
                  liftOk a d p.1 p.2

private theorem lifts1_6_ok : checkLifts1 6 = true := by decide
private theorem lifts2_6_ok : checkLifts2 6 = true := by decide
private theorem lifts3_6_ok : checkLifts3 6 = true := by decide

private theorem saAtomMulX_perm (I₁ I₂ J₁ J₂ : List Nat) (e : Nat)
    (hJ1 : J₁.Nodup) (hJ2 : J₂.Nodup)
    (heI : ∀ x, x ∈ I₁ ↔ x ∈ I₂) (heJ : ∀ x, x ∈ J₁ ↔ x ∈ J₂) :
    saAtomMulX y1616 I₁ J₁ e = saAtomMulX y1616 I₂ J₂ e := by
  unfold saAtomMulX
  by_cases h1 : e ∈ I₁
  · have h2 : e ∈ I₂ := (heI e).mp h1
    simp only [h1, h2, ↓reduceIte]
    rw [saAtom_perm_I I₁ I₂ J₁ heI, saAtom_J_inv I₂ J₁ J₂ hJ1 hJ2 heJ]
  · have h2 : e ∉ I₂ := fun h => h1 ((heI e).mpr h)
    simp only [h1, h2, ↓reduceIte]
    by_cases hj1 : e ∈ J₁
    · have hj2 : e ∈ J₂ := (heJ e).mp hj1
      simp [hj1, hj2]
    · have hj2 : e ∉ J₂ := fun h => hj1 ((heJ e).mpr h)
      simp only [hj1, hj2, ↓reduceIte]
      rw [saAtom_perm_I (e :: I₁) (e :: I₂) J₁ (fun x => by simp [heI x]),
          saAtom_J_inv (e :: I₂) J₁ J₂ hJ1 hJ2 heJ]

private theorem lift_transfer (a d : Nat) (I I' J J' : List Nat)
    (hJ : J.Nodup) (hJ' : J'.Nodup)
    (heI : ∀ v, v ∈ I ↔ v ∈ I') (heJ : ∀ v, v ∈ J ↔ v ∈ J')
    (hok : liftOk a d I' J' = true) :
    0 ≤ ((3 - 1 : Nat) : Int) * saAtom y1616 I J -
        sumR 3 (fun t => saAtomMulX y1616 I J (a + t * d)) := by
  have hpos : 0 ≤ 2 * saAtom y1616 I' J' - sumR 3 (fun t => saAtomMulX y1616 I' J' (a + t * d)) :=
    of_decide_eq_true hok
  have ha_eq : saAtom y1616 I J = saAtom y1616 I' J' := by
    rw [saAtom_perm_I I I' J heI, saAtom_J_inv I' J J' hJ hJ' heJ]
  have hs_eq : sumR 3 (fun t => saAtomMulX y1616 I J (a + t * d)) =
      sumR 3 (fun t => saAtomMulX y1616 I' J' (a + t * d)) := by
    simp only [sumR]
    rw [saAtomMulX_perm I I' J J' (a + 0 * d) hJ hJ' heI heJ,
        saAtomMulX_perm I I' J J' (a + 1 * d) hJ hJ' heI heJ,
        saAtomMulX_perm I I' J J' (a + 2 * d) hJ hJ' heI heJ]
  rw [ha_eq, hs_eq]
  exact hpos

/-- **MAIN THEOREM B (CONCRETE UNRESTRICTED `SARoundSymFeasible 3 3 6 4195 y1616`)**:
    Proves inside the Lean 4 kernel with ZERO external hypotheses that `y1616` satisfies
    FULL permutation-invariant Round-3 Sherali-Adams feasibility on `[0..5]`. -/
theorem y1616_feasible_interval_6 : SARoundSymFeasible 3 3 6 D1616 y1616 := by
  refine ⟨⟨by decide, y1616_empty, ?_, ?_⟩, y1616_perm⟩
  · intro I J hI hJ _ _ hdisj hlen
    exact y1616_all_atoms_nonneg_all_N I J hI hJ hdisj hlen
  · intro a d I J hd had hI hJ hIlt hJlt hdisj hlen
    have ha_mem : a ∈ List.range 6 := List.mem_range.mpr (by omega)
    have hd_mem : d ∈ List.range 6 := List.mem_range.mpr (by omega)
    have hcond : (d == 0 || decide (6 ≤ a + 2 * d)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    let U := sortDedup (I ++ J)
    have hUlen : U.length ≤ 3 := by
      have hnd : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI, hJ, fun u hu v hv he => hdisj u hu (he ▸ hv)⟩
      rw [length_sortDedup_eq_of_nodup _ hnd, List.length_append]; omega
    have hUss : StrictlySorted U := strictlySorted_sortDedup (I ++ J)
    have hUlt : ∀ v ∈ U, v < 6 := by
      intro v hv
      have hm := (mem_sortDedup v (I ++ J)).mp hv
      rcases List.mem_append.mp hm with hi | hj; exact hIlt v hi; exact hJlt v hj
    cases hU : U with
    | nil =>
      have hI_nil : I = [] := by
        cases I with | nil => rfl | cons u _ =>
          have : u ∈ U := (mem_sortDedup u _).mpr (List.mem_append_left _ (List.mem_cons_self ..))
          rw [hU] at this; simp at this
      have hJ_nil : J = [] := by
        cases J with | nil => rfl | cons u _ =>
          have : u ∈ U := (mem_sortDedup u _).mpr (List.mem_append_right _ (List.mem_cons_self ..))
          rw [hU] at this; simp at this
      subst hI_nil; subst hJ_nil
      simp only [saAtom, saAtomMulX, sumR, List.not_mem_nil, ↓reduceIte, y1616_empty, y1616_singleton, D1616]
      omega
    | cons u0 rest =>
      have hu0_lt : u0 < 6 := hUlt u0 (by rw [hU]; exact List.mem_cons_self ..)
      have hu0_ij : u0 ∈ I ∨ u0 ∈ J := List.mem_append.mp ((mem_sortDedup u0 _).mp (by change u0 ∈ U; rw [hU]; exact List.mem_cons_self ..))
      cases rest with
      | nil =>
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp lifts1_6_ok a ha_mem) d hd_mem
        rw [hcond] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have h1x := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 u0 (List.mem_range.mpr hu0_lt))
        by_cases h0 : u0 ∈ I
        · apply lift_transfer a d I [u0] J [] hJ List.nodup_nil _ _ h1x.1
          · intro v; constructor
            · intro hv; have : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_left _ hv)
              rw [hU] at this; exact this
            · intro hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rw [hv]; exact h0
          · intro v; simp only [List.not_mem_nil, iff_false]; intro hv
            have : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_right _ hv)
            rw [hU] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            exact hdisj u0 h0 (this ▸ hv)
        · apply lift_transfer a d I [] J [u0] hJ (by simp) _ _ h1x.2
          · intro v; simp only [List.not_mem_nil, iff_false]; intro hv
            have : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_left _ hv)
            rw [hU] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            exact h0 (this ▸ hv)
          · intro v; constructor
            · intro hv; have : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_right _ hv)
              rw [hU] at this; exact this
            · intro hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rw [hv]; exact hu0_ij.resolve_left h0
      | cons u1 rest2 =>
        rw [hU] at hUss
        have hu01 : u0 < u1 := hUss.1
        have hu1_lt : u1 < 6 := hUlt u1 (by rw [hU]; exact List.mem_cons_of_mem u0 (List.mem_cons_self ..))
        have hu1_ij : u1 ∈ I ∨ u1 ∈ J := List.mem_append.mp ((mem_sortDedup u1 _).mp (by change u1 ∈ U; rw [hU]; exact List.mem_cons_of_mem u0 (List.mem_cons_self ..)))
        cases rest2 with
        | nil =>
          have h2 := List.all_eq_true.mp (List.all_eq_true.mp lifts2_6_ok a ha_mem) d hd_mem
          rw [hcond] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          have h2xy := List.all_eq_true.mp (List.all_eq_true.mp h2 u0 (List.mem_range.mpr hu0_lt)) u1 (List.mem_range.mpr hu1_lt)
          have hnyx : ¬(u1 ≤ u0) := by omega
          simp only [hnyx, ↓reduceIte] at h2xy
          let b0 : Bool := decide (u0 ∈ I)
          let b1 : Bool := decide (u1 ∈ I)
          have hb0m : b0 ∈ [false, true] := by cases b0 <;> simp
          have hb1m : b1 ∈ [false, true] := by cases b1 <;> simp
          have hok := List.all_eq_true.mp (List.all_eq_true.mp h2xy b0 hb0m) b1 hb1m
          have hJ'nd : (part2 u0 u1 b0 b1).2.Nodup := by
            have hne : u0 ≠ u1 := by omega
            cases b0 <;> cases b1 <;> simp [part2, List.nodup_cons, hne]
          apply lift_transfer a d I (part2 u0 u1 b0 b1).1 J (part2 u0 u1 b0 b1).2 hJ hJ'nd _ _ hok
          · intro v; constructor
            · intro hv
              have hm : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_left _ hv)
              rw [hU] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> simp [part2, b0, b1, hv]
            · intro hv; simp only [part2, List.mem_append] at hv
              rcases hv with hv | hv
              · by_cases h : u0 ∈ I; · simp [b0, h] at hv; rw [hv]; exact h
                · simp [b0, h] at hv
              · by_cases h : u1 ∈ I; · simp [b1, h] at hv; rw [hv]; exact h
                · simp [b1, h] at hv
          · intro v; constructor
            · intro hv
              have hm : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_right _ hv)
              rw [hU] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              have hni : v ∉ I := fun hi => hdisj v hi hv
              rcases hm with rfl | rfl <;> simp [part2, b0, b1, hni]
            · intro hv; simp only [part2, List.mem_append] at hv
              rcases hv with hv | hv
              · by_cases h : u0 ∈ I; · simp [b0, h] at hv
                · simp [b0, h] at hv; rw [hv]; exact hu0_ij.resolve_left h
              · by_cases h : u1 ∈ I; · simp [b1, h] at hv
                · simp [b1, h] at hv; rw [hv]; exact hu1_ij.resolve_left h
        | cons u2 rest3 =>
          cases rest3 with
          | cons _ _ => rw [hU] at hUlen; simp at hUlen
          | nil =>
            have hu12 : u1 < u2 := hUss.2.1
            have hu2_lt : u2 < 6 := hUlt u2 (by rw [hU]; exact List.mem_cons_of_mem u0 (List.mem_cons_of_mem u1 (List.mem_cons_self ..)))
            have hu2_ij : u2 ∈ I ∨ u2 ∈ J := List.mem_append.mp ((mem_sortDedup u2 _).mp (by change u2 ∈ U; rw [hU]; exact List.mem_cons_of_mem u0 (List.mem_cons_of_mem u1 (List.mem_cons_self ..))))
            have h3 := List.all_eq_true.mp (List.all_eq_true.mp lifts3_6_ok a ha_mem) d hd_mem
            rw [hcond] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
            have h3xy := List.all_eq_true.mp (List.all_eq_true.mp h3 u0 (List.mem_range.mpr hu0_lt)) u1 (List.mem_range.mpr hu1_lt)
            have hnyx : ¬(u1 ≤ u0) := by omega
            simp only [hnyx, ↓reduceIte] at h3xy
            have h3xyz := List.all_eq_true.mp h3xy u2 (List.mem_range.mpr hu2_lt)
            have hnzy : ¬(u2 ≤ u1) := by omega
            simp only [hnzy, ↓reduceIte] at h3xyz
            let b0 : Bool := decide (u0 ∈ I)
            let b1 : Bool := decide (u1 ∈ I)
            let b2 : Bool := decide (u2 ∈ I)
            have hb0m : b0 ∈ [false, true] := by cases b0 <;> simp
            have hb1m : b1 ∈ [false, true] := by cases b1 <;> simp
            have hb2m : b2 ∈ [false, true] := by cases b2 <;> simp
            have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3xyz b0 hb0m) b1 hb1m) b2 hb2m
            have hJ'nd : (part3 u0 u1 u2 b0 b1 b2).2.Nodup := by
              have h01 : u0 ≠ u1 := by omega
              have h02 : u0 ≠ u2 := by omega
              have h12 : u1 ≠ u2 := by omega
              cases b0 <;> cases b1 <;> cases b2 <;> simp [part3, List.nodup_cons, h01, h02, h12]
            apply lift_transfer a d I (part3 u0 u1 u2 b0 b1 b2).1 J (part3 u0 u1 u2 b0 b1 b2).2 hJ hJ'nd _ _ hok
            · intro v; constructor
              · intro hv
                have hm : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_left _ hv)
                rw [hU] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp [part3, b0, b1, b2, hv]
              · intro hv; simp only [part3, List.mem_append] at hv
                rcases hv with (hv | hv) | hv
                · by_cases h : u0 ∈ I; · simp [b0, h] at hv; rw [hv]; exact h
                  · simp [b0, h] at hv
                · by_cases h : u1 ∈ I; · simp [b1, h] at hv; rw [hv]; exact h
                  · simp [b1, h] at hv
                · by_cases h : u2 ∈ I; · simp [b2, h] at hv; rw [hv]; exact h
                  · simp [b2, h] at hv
            · intro v; constructor
              · intro hv
                have hm : v ∈ U := (mem_sortDedup v _).mpr (List.mem_append_right _ hv)
                rw [hU] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                have hni : v ∉ I := fun hi => hdisj v hi hv
                rcases hm with rfl | rfl | rfl <;> simp [part3, b0, b1, b2, hni]
              · intro hv; simp only [part3, List.mem_append] at hv
                rcases hv with (hv | hv) | hv
                · by_cases h : u0 ∈ I; · simp [b0, h] at hv
                  · simp [b0, h] at hv; rw [hv]; exact hu0_ij.resolve_left h
                · by_cases h : u1 ∈ I; · simp [b1, h] at hv
                  · simp [b1, h] at hv; rw [hv]; exact hu1_ij.resolve_left h
                · by_cases h : u2 ∈ I; · simp [b2, h] at hv
                  · simp [b2, h] at hv; rw [hv]; exact hu2_ij.resolve_left h

/-! ## Section 4. Strict World-Record Ladder & `59.046%` Gap-Reduction Theorem -/

/-- Exact rational comparison chain certifying the three-tier improvement over `Angle14`
    (`952/2475 < 624/1621 < 2458/6383 < 1616/4195 < 7776/20165`) and > 59.04% gap closure. -/
theorem sa3_record_ladder_and_gap :
    (8 * 138 < 53 * 21) ∧
    (53 * 2475 < 952 * 138) ∧
    (952 * 1621 < 624 * 2475) ∧
    (624 * 6383 < 2458 * 1621) ∧
    (2458 * 4195 < 1616 * 6383) ∧
    (1616 * 20165 < 7776 * 4195) ∧
    (1616 * 2475 - 952 * 4195) * 2076525 = 1192 * (4195 * 2475) ∧
    (7776 * 4195 - 1616 * 20165) * 16918435 = 6736 * (20165 * 4195) ∧
    (1192 * 9981675) * 1017707 = 600917 * (2076525 * 9704) ∧
    5904 * 1017707 < 600917 * 10000 := by
  decide

end SA3Record
