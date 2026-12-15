# Preserve a projected function in a recursive call

The argument `fst fam patch` in Sheafification.ElimProp was opaque
to termination checking. The prefix projection matcher required
exactly one receiver after its parameters. A postfix projection
with an application was also opaque.

For an ordinary inductive record projection on a bare variable, keep
the receiver, projection and trailing arguments in both spellings.
Reuse the existing argument comparison. The decrease comes from
matching the enclosing constructor. Neither projecting nor applying
a field supplies a decrease. Leave calls on a computed field opaque,
and keep the coinductive and irrelevant field exclusions.

The [termination tests](../../agda-oxide/semantics/elab/datatypes/termination_test.ml)
accept both spellings and reject a repeated argument, an ordinary
call returning the same tree and a reconstructed node. Agda 2.8.0
agrees on the two spellings and the first two rejections.
Calls through path-valued fields remain a separate question.

See [the source check and control](../bench/history/2026_12_13_projected_descent/README.md).
