# 1267. Split an evaluated dependent pair on its visible tag

[Cubical at 2d159b4d](https://github.com/agda/cubical/blob/2d159b4d0155e98c037cff05330733ed5bbd2f71/Cubical/Data/Nat/Properties.agda#L26-L36)
defines min by inspecting the first component of a comparison paired
with a path to its answer. Both branches discard that path. The proof
minSuc later abstracts just the comparison. In a normalized call to
the generated function, replacing the comparison by w would leave a
witness of w ≡ w where the telescope still expects (n < m) ≡ w.
The auxiliary type checker correctly objects to this replacement.

[Project the first field](../../agda-oxide/semantics/elab/expressions/auxiliary.ml)
when creating the earlier split. The original expression and both
fields must already check. Require a single plain visible with-item
in Cubical mode, a known constructor of an eta-enabled builtin Sigma
with two ordinary explicit fields, and no boundary equations. Inspect
the constructor telescope for the actual type of the first field.
Every leaf must split it by a nullary constructor and discard the
second component with a wildcard. The tag type, context types and
result must reduce to closed global heads. Named evidence, hidden
patterns, dependent results and nested clauses keep the ordinary
path. The new function receives the projection, so the discarded
path never enters its telescope. Rechecking the telescope is unchanged.

The [TagProjection model](../../agda-oxide/semantics/elab/expressions/auxiliary.agda)
proves agreement for both Boolean branches, even across different
witness families. It does not model compilation or general records.
Agda 2.8.0 with double-check and all four Ag2O modes checked 75
definitions and rejected a mutation changing the true branch to no.

The [reduced test](../../agda-oxide/semantics/elab/clauses/abstraction_test.ml)
checks the result and a false equation, and rejects an attempt to use
the proof as a Boolean. [Measurements and the library replay](../bench/history/2026_12_14_tag_projection/README.md)
keep the separate square endpoint failure visible. Extending the rule
to an open result would require showing that no dependency changes.
