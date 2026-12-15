# Normalise partially applied clauses in TC

[Monoid.Base](../bench/history/2026_12_13_package_coverage_bc3dd2dc/README.md#the-next-record-macro)
passes a relation to a macro that normalises it before extracting its
name. A probe that strips the reflected lambdas and reports the name
found IsMonoidHom in Agda 2.8.0 and IsMonoidEquiv in agx. Before
normalisation, Agda also reported IsMonoidEquiv. The choice determines
whether the generated isomorphism takes a function or a whole
equivalence as a parameter. Only the function can be recovered from
the projected field.

Follow the partial-application rule for `Done` in
[Agda's clause matcher](../fixtures/git/agda/src/full/Agda/TypeChecking/CompiledClause/Match.hs#L76-L92).
Both reflected reduction operations infer the input expression, keeping
its trailing hidden binders. During normalisation, follow the leading
lambdas and consume the supplied arguments in binder order. At each
remaining binder, introduce a fresh variable in both the checked
telescope and the clause environment. Read back the body only if the
tree reaches it without a match. Charge the walk to the step and
depth limits. Keep the ordinary evaluator unchanged.

Sealed functions without a visible tree, builtins, rewrite heads,
projections in the supplied spine and branches that still need a
match do not take this path. Nested arguments of a neutral term still
use ordinary kernel readback. This does not implement every reduction
of a partially matched clause.

Agda 2.8.0 with safe double checking and all four agx modes agreed on
the [positive and negative tests](../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml)
for argument order, an implicit binder before a visible one, a blocked
match and an opaque function. The four modes now check all 138
definitions of the original Monoid.Base at Cubical f92da774. The
separate probe spelling the relation with IsMonoidHom directly still
checks in agx while Agda reports unsolved constraints. It remains
outside the corpus. See the [paired measurement](../bench/history/2026_12_13_partial_normalisation/README.md).
