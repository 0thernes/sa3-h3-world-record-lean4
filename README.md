# A twelve-ratio certificate for round-three Sherali–Adams

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache-2.0](LICENSE)

[Paper](paper/main.pdf) · [Source](paper/main.tex) · [Claim register](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limitations](LIMITATIONS.md) · [Citation](CITATION.cff)

This study concerns a linear programming relaxation for the hypergraph of three-term arithmetic progressions in an interval. Its candidate has density **1616/4195**. [Erdős problem 142](https://www.erdosproblems.com/142) remains open. This is an unrefereed research artifact.

## What changed on 20 December 2026

**Correction.** The [previous paper](https://github.com/0thernes/sa3-h3-world-record-lean4/blob/79a3d8564d5b0de13d059b37412b029aa21e9fd9/paper/main.pdf) asserted exact optimality on two finite windows. We withdraw that assertion. The numerical runs saved under `engine/exact_opt_*.json` use floating-point values and two report nonzero violation counts. They do not certify attainment. The revised paper also corrects the quadruple-weight table and the scope of the Lean audit.

## Evidence by claim

| Claim | Evidence | Boundary |
|---|---|---|
| Objective $1616N$ at scale 4195 and nonnegative atoms on at most four sites | [Lean proofs](SA3Record/LowerCert.lean) | Every interval |
| Full round-three feasibility including edge lifts | [Lean theorem](SA3Record/LowerCert.lean) and [Python oracle](scripts/verify_oracle.py) | Lean proves $N=6$. Python also checks $6\le N\le10$. |
| Two prescribed triple faces determine the gap ray | [Lean proof](SA3Record/TwoFaceRigidity.lean) | Assumes compatible equations and positive gaps |
| Lower bound $1616/4195$ for every $N\ge1$ | [Written reduction](paper/main.pdf) and [integer enumeration](engine/sa3_verify_rust.rs) | Depends on the coverage argument and the external computation |
| Affine-model upper bound $7776/20165$ | [35 weighted lifts](data/angle14-upper.json) and [integer checker](scripts/verify_upper.py) | An upper inequality. Finite-window optimality is unresolved here. |

Relative to the [Angle14](https://github.com/0thernes/erdos-142-atlas/tree/8be1b5432482fc5adaedc55bc7e7a530b051c721/lab/sa3-angle14) comparison interval, the exact fraction traversed is $600917/1017707\approx59.046169\%$. The remaining numerical difference is $6736/16918435$. These are comparisons to a specific baseline. We make no mathematical priority claim.

The [Zenodo template](.zenodo.json) follows the [cited source edition](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/79a3d8564d5b0de13d059b37412b029aa21e9fd9). The [metadata precedence rule](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/) makes this file decisive for automated deposits. Before another release, check the title, version and date together. Existing deposits retain their own labels.

## Quick checks

Run from the repository root with Python 3.12, Lean 4.35.0 through elan and a Rust compiler.

```sh
python -B scripts/verify_upper.py
python -B scripts/verify_oracle.py --full-rust
lake build SA3Record PalomarSolution VerifyAxioms
python -B scripts/verify_six_kernels.py --lean-only
```

The [complete replay](REPLICATION.md) includes negative controls. The [fidelity notes](STATEMENT_FIDELITY.md) distinguish the challenge placeholders, solved declarations and historical checker results.

## Reproduce the cited edition

[Release v1.0.3](https://github.com/0thernes/sa3-h3-world-record-lean4/releases/tag/v1.0.3) corresponds to [commit 79a3d8564d](https://github.com/0thernes/sa3-h3-world-record-lean4/tree/79a3d8564d5b0de13d059b37412b029aa21e9fd9). The [citation](CITATION.cff) and [release version](VERSION) identify that published edition. Its Lake package carried version 1.0.0.

The working [Lake package](lakefile.toml) is **1.0.4-dev**. [Corrections](CHANGELOG.md) postdate the release. For the corrected paper or a replay, report the exact commit of the checkout used. Historical deposits refer to their own editions. No tagged release has been replaced.
