# Resolve overloaded pattern synonyms at a use of a local binding

In logrel-mltt's `Definition.LogicalRelation.Irrelevance`,
`Bᵣ′ W a b c d e f g h i` stands for `Bᵣ W (Bᵣ a b c d e f g h i)`.
The two constructors have different owners. A later argument supplies
the outer datatype of the unannotated local. Picking a constructor
just by counting arguments would incorrectly accept an unused binding.

Reuse the constructor obligation in contexts that permit deferred local
types. Keep the resolved synonym and original syntax under the lexical
context of the binding. Save the operands before synonym expansion,
which creates checker closures. The existing restrictions on callbacks
and instance arguments still apply. Treat a synonym as applied even
when no actuals are present since its body can supply operands.
When a use fixes the result head, run ordinary synonym checking with
the saved syntax and compare the term with the typed placeholder.
This also checks any omitted parameters against the function type.
An unresolved obligation still fails at declaration completion.

The next problem was a typed let in
`Definition.LogicalRelation.Substitution.Introductions.Fst`. Its
replacement `[fstp]` refers to the outer proof of the same name.
Install the signature for clause lookup but wait until the right-hand
side has been checked to hide the variable in the context. This extends
[sequential rebinding](1241_let_shadowing.md). Later declarations see
the replacement. A reference without an outer binding cannot recurse.

The [synonym](../../agda-oxide/semantics/elab/notations/synonym_terms.agda)
and [local composition](../../agda-oxide/semantics/elab/clauses/definitions.agda)
examples prove which field and binding are observed at arbitrary inputs.
Agda 2.8.0 with double checking and four Ag2O modes checked 35 and 65
definitions respectively. These are source-level laws. Connecting
them to the stored environment and retry implementation remains open.

[Package results and costs](../bench/history/2026_12_14_local_synonyms/README.md)
include the remaining resource limits.
