# Infer the domains of a binary map from its source

[Agda-unimath's coproduct decomposition](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/coproduct-decompositions.lagda.md#L264)
transports a family containing `inl y ＝ (map-coproduct f g) (source a)`.
Here `g` maps a dependent pair over unit to its second component. Checking
it against the result alone can specialize its hidden family to a
constant metavariable. The source already supplies the whole family.
Recovering that information later requires solving a metavariable at a
non-variable argument such as `(f x , refl)`.

[Regroup](../../agda-oxide/semantics/elab/expressions/expression.ml) a resolved
global prefix with two explicit operands and a parenthesized final
argument. Require a signature taking two functions, with the same
datatype heading the input, output and expected result. Keep the
grouping inside every operand. Local shadowing, notation and macros
retain their existing paths.

[Check the source first](../../agda-oxide/semantics/elab/expressions/heads.ml)
when all three nondependent operands are waiting, relevant and
unerased, and any earlier arguments are ready. Require the unresolved
function domains to be convertible to the respective final parameters
of the source type and check its head against the result. Each
operand goes through the usual checking operation exactly once.
Build the application in its written order. No equality, assignment
or resource check is removed.

[Tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) include the
parenthesized and flat forms, a wrong unit argument, wrong source,
inconsistent result and unresolved hole. [The comparison](../bench/history/2026_12_14_map_domains/README.md)
also measures a map whose family is constant. Extending this check
to dependent function arguments remains open.
