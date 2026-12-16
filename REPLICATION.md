# Replication Guide — Pillar 7 (`07_SA3_H3_WorldRecord_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib dependencies), Python 3.12+, Rust `rustc` (optional for full 45.4M-system all-Q replay)

## 1. Build & Audit Lean 4.35.0 Formalization (Local Checker Suite)

```powershell
lake build SA3Record PalomarSolution VerifyAxioms
lake env lean VerifyAxioms.lean
python scripts/verify_six_kernels.py
```

Expected: `6/6` local checker runs PASS across 4 distinct typechecker implementations (`lean`, `leanchecker --fresh`, and `leanchecker-paranoid --fresh` sharing Lean's kernel, plus independent external checkers `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`) with `16/16` audited declarations strictly within `[propext, Classical.choice, Quot.sound]` (`target_two_face_rigidity` uses `[propext, Quot.sound]`; `target_all_N_atoms_and_interval6_sa3` and `target_record_ladder_and_gap` use `[propext, Classical.choice, Quot.sound]`). Palomar's separate sandboxed workflow independently verifies Lean's kernel, `con-ron --verified`, and `nanoda_bin`.

## 2. Independent Zero-Float Python Oracle & Negative Tamper Suite

```powershell
python scripts/verify_oracle.py
python scripts/tamper_test.py
```

Expected: both exit `0`, confirming exact JSON<->Lean sync, the 960-shape bijection over all 3,456 directed pairs, all 16 four-site atoms across all 13 `kind0` + 960 `kind1` classes, all `48,313` concrete Round-3 lifts on `N = 6..10`, exact rational gap closure `600917/1017707 = 59.046169%`, and clean rejection of all 4 tamper attacks (including the tight witness `AP=(0,4,8), I=[], J=[1,3,9]` dropping from `0` to `-9` at `a = 1617`).

## 3. Full All-Q (`forall N >= 1`) 45,382,039-System Exact `i128` Rust Replay

```powershell
rustc -O engine/sa3_verify_rust.rs -o sa3_verify_rust.exe
.\sa3_verify_rust.exe data/cert_sa3_world_record.json
```

Expected (`~1.6s` on multi-core CPU): `45,382,039` rational affine systems checked (`min_lift = 0`, `1,190,217` tight lifts, `min_4_atom = 0`, `negatives = 0`, `PASS`).
