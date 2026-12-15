# Split a hidden or nested constructor before projecting

Two [agda-unimath](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
definitions compute a record type from an input pattern.
[Multiplication of units](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/elementary-number-theory/unit-elements-standard-finite-types.lagda.md#L87)
exposes the record after a hidden successor pattern.
[Reflexivity of a graph fiber](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/graph-theory/fibers-morphisms-reflexive-graphs.lagda.md#L89)
does so after matching `refl` inside a pair. Checking the fields first
asked for a projection on a family still blocked by a neutral argument.

In [define_group](../../agda-oxide/semantics/elab/clauses/definitions.ml),
keep the existing requirement of a rigidly blocked application of
an unsealed function. Inspect parenthesized, hidden and instance
arguments of the first projection clause using the ordinary argument
pattern parser. Require one resolved constructor. An eta record by
itself does not justify a split, so look through its children for a
constructor that does. Charge the core budget for each constructor
visited. Ambiguous constructors and variables provide no such evidence.

This choice changes the order of checking. The mixed clause path checks
the original patterns against the telescope, then checks projections in
the refined branch. Field completeness, constructor coverage, termination
and unresolved goals remain mandatory. The [tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
include incomplete fields, a missing zero case, a variable in place
of `refl`, a mismatched binder, a loop and an unsolved hole.
Support for a split visible only in a later clause remains open.

The [comparison](../bench/history/2026_12_14_hidden_copatterns/README.md)
records three original modules and the extra cost on a control with an
already known record result.
