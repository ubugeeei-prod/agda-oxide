# Ordinary overloaded projections

For [decision 0809](../../../decisions/0809_overloaded_instances.md), open
two records with a field named `f`, one of type `A → A` on `R (A : Set)`
and the other of type `Nat → Nat` on `S`. Check 128 independent functions
`gᵢ : R Nat → Nat` with bodies `gᵢ r = f r 3`. Neither opening uses
instance syntax. Agda 2.8.0 accepted the source with double checking.
Both pinned OxCaml dev binaries had to exit successfully and report
134 definitions on every run.

Darwin arm64, ten alternating fresh-process pairs per batch after two
warm-up pairs, with a concurrent corpus run. Times are wall medians in ms.

| Implementation | Baseline 5b4a4760 | Changed |
| --- | ---: | ---: |
| [First draft](overloads.csv) | 10.405 | 11.035 |
| [Construct the checked argument only on fallback](overloads2.csv) | 8.895 | 8.785 |
| [Repeat](overloads3.csv) | 9.565 | 9.455 |

The control measures the unaffected ordinary path. The variation between
batches exceeds the final paired differences. No speedup is claimed.
