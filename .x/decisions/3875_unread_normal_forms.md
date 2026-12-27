# Leave a normal form that takes too long to read

Three modules of TypeTopology ran out of steps while the checker read a value back
into a term. The value itself is small, because its parts are shared. Its normal form
writes every part out again. In each case a cheaper answer was available.

| Module | What was read back | What is used instead |
| --- | --- | --- |
| `Groups/MoreGroupsArticle` | the types of the members that `open M arguments` copies | the declared type at the arguments |
| `Locales/LawsonLocale/PointsOfPatch` | the same, and a reference in a generalized signature | the name of the reference |
| `Locales/Spectrality/LatticeOfCompactOpens-Duality` | a solved argument, to find the calls of its termination group | the names that the value reaches |

The ordinary reading runs first, within a limit (`Term.attempt`). Its steps stay charged
to the module. Only when the limit ends it does the alternative apply. So a module that
stayed below the limits is checked exactly as before.

## Declared types

[`applied_arguments.ml`](../../agda-oxide/semantics/elab/declarations/applied_arguments.ml)
substitutes the elaborated arguments into the declared type of the member. Both forms
are the same type. The declared one is not normal, and every use of the member evaluates
it again. The limit is therefore high, 2^23 steps. With 2^19 the declared types of
`Categories/Adjoint/Monadic/Crude` and `Categories/Category/Complete/Properties/SolutionSet`
replaced types that were worth reading, and both modules ran out of steps later. 2^22
was still too low for `Crude`.

This needs arguments without open metavariables and a context without local definitions.
Otherwise the type is read back to the end.

## Names in a generalized signature

A signature that generalizes variables writes out the references that captured one,
because the name alone would hide the metavariable. If the value holds no open
metavariable, the name is as good. It must still be the second choice. Keeping such
names from the start left constraints unsolved in agda-core (`Rules/Typing`,
`Rules/Unification`), in two `Soundness/LogRel` modules of mech-type-theories and in
`Transitivity` of the graded type theory.

## Names that a value reaches

[`value_graph.ml`](../../agda-oxide/semantics/core/term/value_graph.ml) reads a value
without evaluating it. It follows solutions, captured environments and, where the
caller asks for it, the clauses of functions. It also reads arguments that evaluation
would discard. The erasure check already worked this way and now shares the walk
([3315](3315_long_erasure_walks.md#read-the-names-first)).

The [specification](../../agda-oxide/semantics/core/term/value_graph.agda) proves for a
small calculus that evaluation reaches no new name. What the walk does not find cannot
occur in any reduct. The converse is false, and the file has the counterexample. It does
not cover the table of visited nodes.

For termination this means that a function can be counted as mentioned when its normal
form does not mention it. The group then has more members. Their calls are still read
from the clauses, so no call is missed.

The walk recognizes shared nodes by identity. A hash of the first parts selects a bucket
of 16 nodes. A node enters its bucket after its parts. Entered before them, a node with
more than 16 similar parts would be gone again when its sibling is compared.

## Tried and left out

- Deciding from the graph whether to retry a solution later. It solved no module and
  made `Bag-equivalence` in Equality run out of steps.
- Letting the erasure check of an unfinished solution wait after 4,096 steps, and
  pruning by the variables of the graph. Neither changed a result.

[Measurements](../bench/history/2026_12_27_unread_normal_forms/README.md).
