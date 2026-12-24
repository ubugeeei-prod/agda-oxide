# Bind the variables that only other variables mention under their own names

Agda generalizes a signature over the variables it mentions and over the ones
that their types mention. A variable `n` reached only through the type of `Δ` is
bound as `Δ.n`. A clause can therefore not name it with `{n}`, and an `n` written
in the clause is another variable. agx bound both as `n`.

[`telescopes.ml`](../../agda-oxide/semantics/elab/expressions/telescopes.ml) now records which
variables the signature itself mentions and names the others after their owner.

When the type of a mentioned variable contains a hole, as in
`variable ∇ : DCon (Term 0) _`, a later parameter can decide the hole. Telescopes
of untyped parameters infer such variables together with the parameters.

One difference is left: a variable that the signature mentions both directly and
through another variable is one variable in agx and two in Agda.

[Measurements](../bench/history/2026_12_25_graded_type_theory_roots/README.md).
