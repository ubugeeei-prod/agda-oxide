# Track locally opened fields of applied variables

A local `open R (f x)` closes the field over the surrounding context.
Its copy is withheld during termination checking. Read the saved body
only for a direct copy of a canonical inductive field applied to a
variable with arguments. Recover the captured variable's position and
preserve the applications with opaque inputs. The separate traversal
of the copy still checks all calls, including those in the inputs.

Agda 2.8.0 with double checking and the native tests agree on a tree
traversal via opened `snd` and reject recursion through an opened field
alone. The symmetry checks in both MLTT and NonCumulative now proceed
past `𝕌-sym`. Later dependent with clauses still fail at lines 461 and
605 of their respective Semantics/Properties/PER modules.

See the [control measurements](../bench/history/2026_12_18_opened_applied_records/README.md).
