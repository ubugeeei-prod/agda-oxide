# Path endpoints in with-clauses

On upstream Cubical `f92da774`, 19 roots stopped on interval
with-clauses. The [individual checks](targets.tsv) add
Axiom.Omniscience and Data.Nat.Omniscience. Twelve now reach
termination checking for `remove1` in HITs.FiniteMultiset.Properties.
Four reach a termination check in Codata.Conat.Properties and one
reaches an unsolved implicit argument in Data.Nat.Lower.

The [378 paths](checked.txt) include the
[previous 376](../2026_12_13_large_descriptors/README.md).
Check them together with three workers. All passed, and the four
evaluators produced identical stdout on the two additions with two
workers. Agda 2.8.0 accepted the same set using the
[importer procedure](../2026_12_13_reflected_set/README.md) with name
Checked100 and SHA-256
`2f2105fb90770a1ef5d7c3c82a1bb8887ba51c2aeba5c3ea58d77d6e632757da`.

## Control

Follow the [paired procedure](../2026_12_13_unary_transport/README.md#equal-output-control)
on Structures.MultiSet and HITs.James.Base. Each pair produced
identical output with eight and 18 definitions. Other package checks
ran concurrently. [Eight timed pairs](pairs.csv) gave these medians.

| Build | Wall ms | User ms | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| dfde9f13 | 655 | 940 | 145,686,528 |
| [Candidate](../../../decisions/1013_path_with.md) | 655 | 955 | 146,104,320 |

Wall time was unchanged. User time rose 1.6% and peak RSS rose 0.3%.
Both increases are within the spread of the samples.
