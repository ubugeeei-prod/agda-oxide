# Use the relevance of local proof arguments in provisional function types

In Calf.Phase.Open line 63, cong receives a lambda applying its argument
to a local proof. Its function type is still unknown. The guarded equation
previously fixed the domain to be relevant before the equality argument
could determine that it was a proof domain.

Under --prop, inspect a single local identifier's type in the current
context. Set the provisional binder to irrelevant if the local is a proof.
Keep the domain metavariable, visibility, normal argument checks and
guarded equation. A proof of a different proposition must still fail.
Compound arguments and names outside the local context remain open.

The native expression suite and Agda 2.8.0 with --double-check agree on
the positive example and the mismatched proof. See the [controls](../bench/history/2026_12_17_guarded_proofs/README.md).
Calf.Phase.Open still reports the unsolved argument of cong₂ on line 52.
