# 1176. Expand applied pattern synonyms in let bindings

Agda-unimath defines the infix pair pattern `_,_` as a synonym for
`pair`. In `set-theory.countable-sets`, consecutive patterns headed
by this synonym were collected as clauses of one local function.
Its inferred signature was missing. With just one binding as in
`foundation.types-with-decidable-dependent-pair-types`, the projected
field names stayed out of scope.

Extend the [consecutive pattern rule](0251_separate_consecutive_let_patterns.md)
to a synonym applied to arguments. Keep the existing local scope and
clause restrictions. The ordinary pattern elaborator resolves overloads,
checks arity and expands the synonym. The binder then checks record eta,
variable uniqueness and relevance before exposing projections to the
next declaration.

A first version treated a bare synonym name as a pattern too. Agda
2.8.0 accepts `let z = n in z` after `pattern z = zero`. Keep this
local definition on the ordinary path even if the synonym has no
parameters.

The [Agda witness](../../agda-oxide/semantics/elab/expressions/binders.agda) shows
that consecutive synonym patterns select the second dependent field
by projection. The [executable checks and timings](../bench/history/2026_12_14_let_pattern_synonyms/README.md)
exercise the elaborator and the original library modules.
