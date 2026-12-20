# Matching the claims to their statements

The [definitions](SA3Record/SA3Defs.lean) work with integer masses, a normalization factor $D=4195$, Boolean idempotence and the disjoint-list convention. A lifted edge tests at most three literals. An atom tests at most four.

[PalomarChallenge.lean](PalomarChallenge.lean) is the comparison specification and contains placeholders. [PalomarSolution.lean](PalomarSolution.lean) supplies the corresponding proofs. The [comparator configuration](comparator.json) and [dependency audit](VerifyAxioms.lean) are separate checks.

| Compared declaration in `PalomarChallenge` | Actual content |
|---|---|
| `target_all_N_atoms_and_interval6_sa3` | Objective and atom properties for arbitrary interval size, full feasibility for six sites |
| `target_two_face_rigidity` | Positive gaps satisfying both face equations lie on the cross-product ray |
| `target_record_ladder_and_gap` | Integer comparisons for the stated rational numbers and relative gain |

The dependency audit requests these three targets and thirteen companion declarations. Allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. Output from the older 17-declaration receipt cannot replace this audit.

The formal targets do not include the exhaustive rational edge-lift enumeration, an exact finite-window optimum or the asymptotic formula in Erdős problem 142. See [the claim register](CLAIMS.md) for their separate status.
