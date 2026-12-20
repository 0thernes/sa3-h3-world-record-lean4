# Pillar 7: Improved `1616/4195` Round-3 Sherali-Adams Lower Bound on `H_3(N)`, Universal Two-Special-Face Rigidity, and Upper-Endpoint Stability

## Reproduce the cited edition

[Release v1.0.3](https://github.com/0thernes/sa3-h3-world-record-lean4/releases/tag/v1.0.3) corresponds to [commit 79a3d8564d](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/79a3d8564d5b0de13d059b37412b029aa21e9fd9). The [citation](CITATION.cff) and [release version](VERSION) identify that edition. The version in [lakefile.toml](lakefile.toml) identifies the Lean package and remains 1.0.0. A later checkout can contain editorial changes. For a modified source tree, include its actual commit when reporting a replay.

The deposit links below describe their own archived versions. Automated checks cover the inputs and declarations specified by each verifier. They do not establish research priority or independent peer review.

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **Contact / Web / GitHub:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0
- **Archival Provenance:** Zenodo Concept DOI [`10.5281/zenodo.25246157`](https://doi.org/10.5281/zenodo.25246157) (v1.0.1 Version DOI [`10.5281/zenodo.25246158`](https://doi.org/10.5281/zenodo.25246158), archiving the GitHub release bundle with Lean sources, exact Rust/Python verifiers, and unrefereed PDF/LaTeX preprint) · Software Heritage `swh:1:snp:adc3d339b619d52a660f9d03e212471bfd447ba7` · OpenAIRE `od______2659::b608212f546d59e83d6e8dcbd808ac80`
- **Dossier Target:** Point 26 & Class-5 Concern #24 (`SA_3(H_3)` asymptotic bracket)
- **Erdős Problem #142 Status:** **OPEN.** Unrefereed preprint and machine-checked Lean 4 formalization (no peer-reviewed journal DOI). This standalone artifact improves on our prior 6-ratio `Angle14` lower bound (`952/2475`) for the Round-3 Sherali-Adams LP relaxation of the 3-AP hypergraph `H_3(N)`; it does not resolve Erdős Problem #142.

## Summary of Results

We improve on the prior 6-ratio `Angle14` lower bound `952/2475 = 0.384646465...` (from `0thernes/erdos-142-atlas`) for the Round-3 Sherali-Adams relaxation `SA_3(H_3(N))/N` across **all `N >= 1`**, establishing a three-tier exact rational ladder culminating in a 12-ratio pseudo-distribution with 4-digit exact denominator `D = 4195`:

| Tier / Baseline | Special Ratios | Exact Density | Decimal | Gap Closed (vs `[952/2475, 7776/20165]`) | Affine Systems Checked |
|---|---:|---|---:|---:|---:|
| Rook baseline | 0 | `8 / 21` | `0.3809523810` | — | Universal |
| 1-ratio `SA_3` | 1 | `53 / 138` | `0.3840579710` | — | Universal |
| Prior `Angle14` record | 6 | `952 / 2475` | `0.3846464646` | `0.000%` | `6,528,583` |
| **Tier 1 (`p7`, new)** | **7** | **`624 / 1621`** | **`0.3849475632`** | **`30.971%`** | **`9,968,299`** |
| **Tier 2 (`p9`, new)** | **9** | **`2458 / 6383`** | **`0.3850853830`** | **`45.148%`** | **`20,084,431`** |
| **Tier 3 (`p12`)** | **12** | **`1616 / 4195`** | **`0.3852205006`** | **`59.046%`** | **`45,382,039`** |
| `Angle14` Følner upper bound | — | `7776 / 20165` | `0.3856186462` | `100.000%` | Exact opt on `[0,30]` & `[0,36]` |

- **Exact gain over `Angle14`:** `1192 / 2076525 ≈ +0.000574036`.
- **Exact remaining open width:** `6736 / 16918435 ≈ 0.000398146` (shrunk from `9704 / 9981675 ≈ 0.000972182`).
- **Exact fraction of gap closed:** `600917 / 1017707 = 59.046169%`.
- **Upper-Endpoint Stability:** Exact cutting-plane LP confirms `7776 / 20165` is the exact global optimum over all `572,196` primitive edge-lift rows on `[0, 30]` (`n_viol = 0`, `max_v = 4.95e-15`) and remains unchanged across all `1,243,944` edge-lift + degree-4 atom rows on `[0, 36]`.

## Repository Contents

- `SA3Record/SA3Defs.lean` — Zero-Mathlib `SARoundFeasible` / `SARoundSymFeasible` definitions and exact `y1616` (`D = 4195`, 12 ratios, 13 `kind0` + 146 nonzero `kind1` rules).
- `SA3Record/LowerCert.lean` — Unconditional all-`N` four-site atom nonnegativity (`y1616_all_atoms_nonneg_all_N`), `no_three_ratio12_faces`, concrete `SARoundSymFeasible 3 3 6 4195 y1616`, and exact ladder theorem.
- `SA3Record/TwoFaceRigidity.lean` — Universal Two-Ratio-Face Affine Rigidity theorem (`two_ratio_face_unique_ray`) and `146`-entry structural audit (`quadKind1Table_well_formed`).
- `PalomarChallenge.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`, `comparator.json`, `kernel_audit_6kernels.json` — Palomar-ready targets (3 compared declarations in `PalomarChallenge.lean`, 108 lines, zero local imports). Comparator allowlist is `[propext, Classical.choice, Quot.sound]`; exact live `#print axioms` output: `target_all_N_atoms_and_interval6_sa3` (`[propext, Classical.choice, Quot.sound]`), `target_two_face_rigidity` (`[propext, Quot.sound]`), `target_record_ladder_and_gap` (`[propext, Classical.choice, Quot.sound]`). Locally verified by Lean 4.35.0 (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, sharing Lean's kernel) plus three independent external typecheckers (`con-leche`, `con-ron`, `nanoda_bin`); separately verified in Palomar's sandboxed workflow by Lean's kernel, `con-ron`, and `nanoda_bin`.
- `data/cert_sa3_world_record.json` — Complete machine-readable exact integer certificate (all 3 tiers).
- `engine/sa3_lower_enum.rs`, `engine/sa3_verify_rust.rs`, `engine/exact_int_*.json`, `engine/exact_opt_*.json` — Multi-threaded exact `i128` affine-arrangement enumerator and standalone `45,382,039`-system verifier.
- `scripts/verify_six_kernels.py`, `scripts/verify_oracle.py`, `scripts/tamper_test.py` — Independent verification and negative tamper suites.
- `paper/main.tex`, `dist/Donahue_2026_sa3_h3_world_record_lean4.pdf`, `dist/arxiv_submission.tar.gz` — Publication-ready AMS-LaTeX white paper and clean-room arXiv source bundle.
