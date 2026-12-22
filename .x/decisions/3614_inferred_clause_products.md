# Recover written products of direct clause arguments

The [lambda product check](3613_inferred_lambda_products.md) does
not cover the common case of a proof function bound directly by a
clause. Use its checked domain for a single named argument when the
clause slots are still in order and the macro is running in the
original context. Skip module parameters, refined variables and
clauses with boundaries. Require a written product, a solved hidden
type and the same conversion check as for lambda arguments.

Agda 2.8.0 with double checking and all four release modes accept a
hypothesis with the written unit domain. They all report the macro's
error for a definition equal to unit. Both variants previously
withheld the quotation. The constant lambda controls with addition
still distinguish the same domains.

The pinned Propositional example advances from 164:22 to 193:39.
Which arguments of an equality step are available for a nested
proof macro? No file is credited.

See the [control measurements](../bench/history/2026_12_23_inferred_clause_products/README.md).
