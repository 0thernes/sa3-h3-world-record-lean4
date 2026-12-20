# Reproduce the twelve-ratio study

Start with a clean Git checkout of the desired revision. Run all commands from the repository root. Record `git rev-parse HEAD`. Use Python 3.12, Rust with `rustc` available on PATH and elan with Lean 4.35.0. Python checks use only the standard library. The optional exploratory LP programs use NumPy and SciPy.

## Source and publication checks

```
python -B scripts/verify_edition.py
python -B scripts/verify_upper.py
```

The first command compares the tracked file list to `CHECKSUMS.sha256`, checks both PDF copies, opens the source archive and compares the 13 printed rows with the JSON and Rust constants. The hashes establish consistency with the checked-out revision. Authenticate the revision separately through Git. The second command expands 35 weighted lifts and rejects 35 single-weight mutations. The input is copied from the [pinned Angle14 study](https://github.com/0thernes/erdos-142-atlas/blob/8be1b5432482fc5adaedc55bc7e7a530b051c721/lab/sa3-angle14/upper.json).

## Lean and negative controls

```
elan toolchain install leanprover/lean4:v4.35.0
lake build SA3Record PalomarSolution VerifyAxioms
python -B scripts/verify_six_kernels.py --lean-only
lake env leanchecker --fresh PalomarSolution
python -B scripts/test_verification.py
python -B scripts/tamper_test.py
```

The audit expects 16 named declarations and compares the dependencies of each separately. The tampering script checks altered weights and a reversed inequality. A valid control must compile before the script accepts a negative diagnostic. Run with assertions enabled.

The optional command `python -B scripts/verify_six_kernels.py` also needs `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron` and `nanoda_bin` on PATH, in addition to Lean and `leanchecker`. The six modes include three sharing Lean's kernel. A missing checker fails the requested mode. Current receipts go under `.lake/build/`. The checked-in [legacy receipt](kernel_audit_6kernels.json) is historical.

## Independent enumeration

```
python -B scripts/gen_sa3_defs.py --check
python -B scripts/verify_oracle.py --full-rust
```

The first check compares the generator output with the current Lean definitions. The second also tests finite intervals, shapes and the exact fractions. With `--full-rust` it compiles the separate verifier from source with overflow checking. Set `SA3_THREADS` to a positive integer to limit worker count. The expected result has 762 planes, 45,382,039 accepted systems, 1,190,217 tight lifts, both minima zero and no negative values. See [the paper](paper/main.pdf) for the additional coverage argument. Omitting `--full-rust` skips the Rust enumeration.

## Paper

Use Tectonic with BibTeX support from the `paper` directory. Run `tectonic --keep-intermediates main.tex`. The [source bundle](dist/arxiv_submission.tar.gz) includes the TeX, BibTeX database and rendered bibliography. The [distributed PDF](dist/Donahue_2026_sa3_h3_world_record_lean4.pdf) retains its original filename for link compatibility. Build timestamps and installed fonts can change PDF bytes. Compare content and the source revision.

The exploratory files `engine/solve_sa3_*.py` are outside the certificate replay. For the cutting-plane search compile `engine/sa3_sep.rs` as `engine/sa3_sep` on Unix or `engine/sa3_sep.exe` on Windows. The stored numerical runs have the [limitations described here](LIMITATIONS.md).
