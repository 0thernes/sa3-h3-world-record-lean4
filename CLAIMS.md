# Claims Register — Pillar 7 (`07_SA3_H3_WorldRecord_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Erdős Problem #142 Status:** **OPEN.** This pillar strictly narrows the asymptotic Round-3 Sherali-Adams (`SA_3(H_3)`) LP value bracket; it does not resolve Erdős Problem #142.

## Machine-Checked Lean 4.35.0 Theorems (Zero Mathlib, Standard Axioms Only)

| Claim ID | Lean Theorem | Exact Mathematical Statement | Verification Boundary |
|---|---|---|---|
| C1 | `SA3Record.y1616_perm`, `y1616_empty`, `y1616_singleton`, `y1616_sum_all_N` | Exact integer-scaled (`D = 4195`) 12-ratio pseudo-distribution `y1616` is permutation-invariant, normalized (`y [] = 4195`), and achieves objective sum `1616 * N` (`1616 / 4195 = 0.3852205005959...`) for **every** `N : Nat`. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C2 | `SA3Record.no_three_ratio12_faces`, `quad_all16_atoms_nonneg`, `y1616_all_atoms_nonneg_all_N` | **Unconditional all-`N` four-site atom nonnegativity:** for every `N : Nat` and every disjoint `Nodup` pair `I, J` with `|I| + |J| <= 4`, `0 <= saAtom y1616 I J`. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C3 | `SA3Record.y1616_feasible_interval_6` | Concrete full Round-3 Sherali-Adams feasibility `SARoundSymFeasible 3 3 6 4195 y1616` on `H_3(6)`. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C4 | `SA3Record.cross3_proportional`, `two_ratio_face_unique_ray` | **Universal Two-Ratio-Face Affine Rigidity:** fixing any two distinct triple faces of a 4-tuple `(x, y, z) > 0` to any positive ratios forces `(x, y, z)` onto a unique strictly positive 1D rational ray (`0` projective degrees of freedom). | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C5 | `SA3Record.quadKind1Table_well_formed`, `sa3_record_ladder_and_gap`, `three_tier_world_record_ledger` | All `146` nonzero `kind1` quadruple rules are primitive, canonical, AP-free, two-special-face, positive; strict three-tier progression `952/2475 < 624/1621 < 2458/6383 < 1616/4195 < 7776/20165`; exact gap closure `600917 / 1017707 = 59.046169%`. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |

## Independently Verified Exact All-Q (`forall N >= 1`) & Upper-Rigidity Computations

| Claim ID | Artifact | Exact Mathematical Statement | Verification Boundary |
|---|---|---|---|
| C6 | `data/cert_sa3_world_record.json` + `engine/sa3_verify_rust.rs` | Exhaustive zero-float exact `i128` verification of **all 45,382,039 rational affine systems** (`363,056,312` Round-3 AP lifts, `2+` billion 4-site atoms) across all of `Q` (`forall N >= 1`): `min_lift = 0` (`1,190,217` tight), `min_4_atom = 0`, `negatives = 0`. Certifies `SA_3(H_3(N)) / N >= 1616 / 4195` for ALL `N >= 1`. | Exact `i128` Rust verifier (`1.63s`, calibrated to `Angle14` `952/2475` at `err = 0.00e+00`) + independent Python zero-float oracle (`N = 6..10`, `48,313` lifts, exact `3,456`-pair 960-shape bijection) |
| C7 | `engine/exact_int_p7.json`, `exact_int_p9.json`, `exact_int_p12.json` | Three-tier exact integer progression above `Angle14` (`952/2475`): `p7` (`624/1621`, `30.97%`), `p9` (`2458/6383`, `45.15%`), `p12` (`1616/4195`, `59.046%`). | Exact `i128` affine-arrangement enumeration + zero-float rational rounding |
| C8 | `engine/exact_opt_W30_P30.json`, `exact_opt_W36_P36.json`, `exact_opt_ATOMS_W30_P30.json` | Exact cutting-plane LP stability finding: `Angle14`'s `7776 / 20165` is the **exact global optimum** over all `572,196` primitive edge-lift rows on `[0, 30]` (`n_viol = 0`, `max_v = 4.95e-15`) and remains unchanged across all `1,243,944` edge-lift + degree-4 atom rows on `[0, 36]`. | Exact cutting-plane HiGHS LP + independent zero-float check of `y1616` on all `1,243,944` concrete integer rows (`min_slack = 0`, `0` negatives) |
