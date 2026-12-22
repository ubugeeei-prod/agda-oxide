# Recover written products for constant lambda arguments

The [forwarded type argument](3612_forwarded_type_arguments.md)
can itself be a solved metavariable. Normalising its solution loses
both names in the lambda annotation and redexes in the result type.

For a single explicit lambda returning a module parameter, require
the macro signature to use its preceding implicit type as the domain.
Read an unshadowed global type name from the annotation and weaken
the checked parameter domain under the intervening binders and the
lambda. Require the original environment tail, a solved type, a
representable source and conversion to that type. Skip this recovery
under rewriting. Leave all other applications unchanged.

The regression observes the name of the unit type and the application
of addition in `0 + 48 ≡ 42`. Agda 2.8.0 with double checking and all
four release evaluators accept that case. They report the macro's
error for Nat and for a definition equal to the unit type. The same
domain distinction holds with a literal left endpoint. The previous
release withheld the product.

The pinned Propositional module advances from 160:18 to 164:22.
Can a direct clause variable supply the written product of its
declaration? No file is credited.

See the [control measurements](../bench/history/2026_12_23_inferred_lambda_products/README.md).
