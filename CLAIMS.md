# Claims and ways to test them

The table distinguishes the Lean declarations from the mathematical arguments and computations that use them. A failing check calls for investigation of that claim. A successful check has the scope shown below.

| ID | Statement | How to test it |
|---|---|---|
| C1 | The assignment is set-invariant and normalized, with objective $1616N$ at scale 4195. | Rebuild `y1616_perm`, `y1616_empty`, `y1616_singleton` and `y1616_sum_all_N` in [LowerCert](SA3Record/LowerCert.lean). |
| C2 | For disjoint lists without repeated sites and total size at most four, the atom is nonnegative. | Inspect `y1616_all_atoms_nonneg_all_N`. A negative atom satisfying its hypotheses would contradict the theorem. |
| C3 | Full feasibility holds on sites 0 through 5. | `y1616_feasible_interval_6` checks the six-site case. The oracle enumerates lifts for lengths 6 through 10 as a separate finite check. |
| C4 | Two compatible prescribed faces determine a positive gap ray. | `two_ratio_face_unique_ray` quantifies over $i<j<4$, positive ratios and positive gaps satisfying both equations. |
| C5 | $952/2475<624/1621<2458/6383<1616/4195<7776/20165$. | The ladder and ledger theorems compare integers by cross multiplication. They do not prove feasibility for every ratio in the list. |
| C6 | The certificate has 146 nonzero entries among 960 normalized two-special-face keys. | Run the [oracle](scripts/verify_oracle.py) and compare the [integer certificate](data/cert_sa3_world_record.json) with [SA3Defs](SA3Record/SA3Defs.lean). The finite shape enumeration is external to Lean. |
| C7 | The 12-ratio assignment supplies an all-interval lower bound for the relaxation. | Inspect the sampling argument in the [paper](paper/main.pdf) and run the Rust replay with overflow checks. A missed equality pattern or a negative edge lift would invalidate this inference. |
| C8 | The affine moment model satisfies $20165p + 54q \le 7776$ with $q$ the mass at gaps $(2,9,12)$. | [Reconstruct](scripts/verify_upper.py) the signed sum. The former assertion of exact optimality on both windows is withdrawn. |

The lower bound concerns the relaxation. No conclusion on the asymptotic formula for progression-free sets follows from this comparison.
