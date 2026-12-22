# Reduce delayed quotations of products with known domains

When a helper runs inferType before quoteTC, the product it quotes
can lack recorded operand syntax. Extend the [scoped product check](3617_open_product_components.md)
to a checked domain without metavariables. Require the original
context and matching explicit, relevant binders. Keep both components
opaque and replay the body only in the matching extension.

Agda 2.8.0 with double checking and all four release evaluators
accept the delayed quotations of a constant function and a dependent
hypothesis. Both wrong result heads fail. Dropping the dependent
binder or replacing its natural domain with the unit type is rejected
by Agda and unsupported in ag2o. Previously all six probes stopped
at inspection of a withheld term.

The pinned Propositional example advances from 259:18 to 318:36.
How can a macro inspect a second binder when the first binds a
family over a pending carrier? No file is credited.

See the [control measurements](../bench/history/2026_12_23_known_product_domains/README.md).
