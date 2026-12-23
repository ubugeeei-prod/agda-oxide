# Resolve eleven Graded Erasure timeouts with upstream Agda

Resume after [the README examples](3740_graded_readme_timeouts.md),
retaining the interfaces and [the same pinned exports, command and heap limit](3735_graded_type_theory_timeouts.md).
Run each file as the root in table order. Agda 2.8.0 exited with
status zero for all eleven, including Counterexample.

| File | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: |
| `Graded/Erasure/LogicalRelation/Fundamental/Identity.agda` | 46.55 | 28.81 | 2112880640 |
| `Graded/Erasure/LogicalRelation/Fundamental/Nat.agda` | 41.90 | 28.82 | 2055061504 |
| `Graded/Erasure/LogicalRelation/Fundamental/Pi-Sigma.agda` | 38.69 | 28.34 | 2228338688 |
| `Graded/Erasure/LogicalRelation/Fundamental/Quotient.agda` | 34.86 | 25.37 | 2162180096 |
| `Graded/Erasure/LogicalRelation/Fundamental/Unit.agda` | 33.70 | 24.92 | 2204237824 |
| `Graded/Erasure/LogicalRelation/Fundamental.agda` | 30.53 | 26.28 | 2594095104 |
| `Graded/Erasure/LogicalRelation/Fundamental/Counterexample.agda` | 30.70 | 27.46 | 2842935296 |
| `Graded/Erasure/Consequences/Identity.agda` | 52.63 | 39.82 | 2864349184 |
| `Graded/Erasure/Consequences/Non-interference.agda` | 34.47 | 29.32 | 2547089408 |
| `Graded/Erasure/Consequences/Resurrectable.agda` | 71.20 | 61.10 | 4277059584 |
| `Graded/Erasure/Consequences/Soundness.agda` | 58.56 | 40.39 | 2628648960 |

This resolves 18 of the package's 34 timeouts in the
[original audit](../bench/history/2026_12_22_agda_acceptance/README.md)
when combined with the seven earlier successes. The
[ring-theory snapshot](../bench/history/2026_12_23_unimath_ring_theory_index/README.md)
leaves 192 files outstanding in the additional projects. Applying
these 18 results puts 145 in the accepted group and 47 in the
undetermined group. Keep the target at 6,760 and the checked count
at 6,568. The Ag2O checks remain open, as does upstream acceptance
of the additional soundness modules.
