# Defer a pattern lambda with an unknown pointwise endpoint

In a proof of `(x : I) → f x ≡ ?g x`, splitting on a constructor
immediately turns the input of `?g` into a constructor application.
The other argument of a transitivity proof can still determine `g`.
In graded-type-theory and logrel-mltt, that argument supplies the
substitution and weakening required in a nested symmetry proof.

Use the existing pattern-lambda postponement path when the expected
result is the builtin equality and either endpoint has a flexible
head applied last to the fresh input. Check the rigid slot against
the current level after passing hidden binders. An unrelated
metavariable in the result does not trigger this rule. The existing
predicate still requires a matching clause.

The pending check retains the original syntax and lexical context.
It retries when the endpoint becomes known and is forced at the
declaration boundary if still pending. It never infers a default
function or treats a pending equation as solved. Tests require the
proof direction, complete coverage and a term for every hole.

[Control costs and differential checks](../bench/history/2026_12_14_pointwise_endpoints/README.md)
include the overhead of deferring the explicit control. Inferring a
weakening inside a separate congruence proof remains open.
