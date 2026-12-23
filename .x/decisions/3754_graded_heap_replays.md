# Recheck Graded Heap roots after their dependencies finish

Use the same [pinned exports and command](3735_graded_type_theory_timeouts.md)
after the [eleven Erasure roots](3745_graded_erasure_timeouts.md).
Run Agda 2.8.0 in table order, keeping successful interfaces when
a process exhausts its 7 GiB heap. The first Bisimilarity run
stopped in Usage.Reduction. A later invocation imported and built
Bisimilarity. The last row checks that module as a root again with
its interface present. An independent run of Everything had also
started before this last invocation.

| File | Exit | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `Graded/Erasure/Consequences/Soundness/Erased-matches.agda` | 0 | 481.11 | 408.29 | 6931333120 |
| `Graded/Erasure/Consequences/Soundness/Extended-type-theory.agda` | 0 | 41.65 | 37.54 | 3397107712 |
| `Graded/Erasure/Examples.agda` | 0 | 24.37 | 22.21 | 2807218176 |
| `Graded/Heap/Bisimilarity.agda` | 251 (heap) | 122.66 | 101.90 | 6096240640 |
| `Graded/Heap/Examples.agda` | 251 (heap) | 202.31 | 148.72 | 6096896000 |
| `Graded/Heap/Examples/Linearity.agda` | 251 (heap) | 154.81 | 75.64 | 6046744576 |
| `Graded/Heap/Non-interference.agda` | 251 (heap) | 158.30 | 90.97 | 6060982272 |
| `Graded/Heap/Non-interference/Examples.agda` | 251 (heap) | 97.42 | 86.95 | 6057394176 |
| `Graded/Heap/Soundness.agda` | 251 (heap) | 56.36 | 48.44 | 6046711808 |
| `Graded/Heap/Termination.agda` | 0 | 27.32 | 25.62 | 2646507520 |
| `Graded/Heap/Termination/Zero-one.agda` | 0 | 25.07 | 23.50 | 2624487424 |
| `Graded/Heap/Typed/Reduction.agda` | 0 | 32.14 | 26.87 | 2460893184 |
| `Graded/Heap/Bisimilarity.agda` | 0 | 76.67 | 35.54 | 2581463040 |

Seven distinct roots have a successful check, including
Bisimilarity. This brings the number of resolved upstream timeouts
in this package to 25 of 34. Keep the five other Heap results
undetermined. It remains open whether building more dependencies
separately can bring their checks under the heap limit.

The [metric quotient ledger](../bench/history/2026_12_23_unimath_metric_quotients/README.md)
has 190 files outstanding in the 47 additional projects. Applying
these 25 results and the remaining [literature index](3750_unimath_literature_timeouts.md)
to the original audit gives 152 accepted and 38 undetermined.
Only the upstream evidence changes. Ag2O still has to check them.
