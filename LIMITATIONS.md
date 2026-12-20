# Evidence limits and corrections

## What the solver logs establish

The file names below are historical. They contain floating-point objectives and dual multipliers. The recorded `n_viol` values are diagnostics for their respective runs.

| Saved run | Reported violations |
|---|---:|
| [W30_P30](engine/exact_opt_W30_P30.json) | 0 |
| [ATOMS_W30_P30](engine/exact_opt_ATOMS_W30_P30.json) | 102137 |
| [W36_P36](engine/exact_opt_W36_P36.json) | 237595 |

A zero count at a numerical tolerance does not prove exact feasibility. A nonzero count in one run does not rule out a different feasible solution. The exact [Angle14 row sum](scripts/verify_upper.py) proves an upper inequality for normalized, affine-invariant moments. To claim equality one would also need a matching feasible assignment in precisely the same model. Transfer to the unrestricted asymptotic problem needs a separate argument.

## Verification boundaries

* The Lean theorem on full feasibility fixes $N=6$. The all-interval atom theorem covers total literal size at most four. Edge lifts for arbitrary length use the separate sampling argument and Rust verifier.
* The integer program counts nonsingular systems with distinct literal sites. It can encounter one geometric configuration more than once. The output count is a regression check, not a proof of coverage.
* The fixed Rust verifier uses built-in scalar, ratio and one-face weights. It reads the two-face table from the JSON file. Run the companion oracle as well. Editing the JSON alone does not define a new Rust assignment.
* The [historical checker receipt](kernel_audit_6kernels.json) predates the current list of 16 declarations. Lean and its replay modes share a kernel. A local build cannot attest that a hosted service accepted a specific revision.
* AI tools assisted with search, implementation, proofs, editorial corrections and verification. No external peer review or priority determination is claimed.
