# Check dependent family binders in reflected telescopes

A tactic can extend its context with a family over a pending
carrier and then with an element of that family. Replay each
[product component](3619_known_product_domains.md) only after checking
the entire extension back to its original prefix. Keep the exact
domain, conversion and modality checks at every step.

The ordinary kernel cannot infer a sort for an unsolved carrier.
For a family into a finite universe independent of its argument,
read the carrier universe from the pending typing obligation only
in the original environment with exactly the recorded application.
Use the usual successor and product sort operations. The obligation
remains pending and neither component gains visible syntax.

Agda 2.8.0 with double checking and all four release evaluators
accept the two dependent binders, the pending family and its universe
polymorphic variant. They reject a wrong result head, missing inner
binders and changed inner or outer domains. Scope changes remain
unsupported. An earlier trial passed the binder along but failed when
checking the sort of the pending carrier.

Propositional still stops at 318:36. It can now count both arguments.
How can the second domain be checked after applying the first argument
to a fresh metavariable? No file is credited.

See the [control measurements](../bench/history/2026_12_23_dependent_family_binders/README.md).
