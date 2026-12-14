# 1255. Keep a written family independent of a fixed index

Given a generalizable family `P : A → Set`, a local `p : P a` and
an inherited family for `f`, comparing `p` and `f x` can require
`P a = f.P x`. Agda 2.8.0 reports that the local variable `a` escapes
the scope of the inherited family. Ag2O could solve the written
parameter `P` to `λ _ → f.P x` and accept the declaration.
This loses a universally quantified argument without identifying two
written names, so [the collision check](1253_distinct_variables.md)
does not catch it.

While checking assigned written variables, inspect a relevant,
unerased lambda under a fresh rigid argument. Reject a direct
application of a kept family to a kept outer index when both spines
carry the original context in order. This covers an assignment that
discards the lambda argument. The eta expansion `λ a → f.P a`
passes its binder and remains eligible for generalization.
This adds one bounded evaluation on the matching path with no
persistent state.

[The controls](../bench/history/2026_12_14_fixed_fibre/README.md)
exercise both equality orientations. The rule does not address
arbitrary structured solutions, same-index blocked equations or
anonymous arguments. The remaining differences need a more general
account of which variables are rigid during signature elaboration.
