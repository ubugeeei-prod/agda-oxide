# Check binders introduced by partially applied pattern synonyms

Cubical.Data.NatMinusOne.Base uses a pattern synonym as the implementation
of a conversion from natural literals. After the visible parameter the
conversion takes an instance proof of its constraint. Expanding only
the visible lambda tried to use a number as an instance function.

Read hidden binders from the expected type as for ordinary lambda bodies.
They introduce slots but consume no visible synonym parameters. Check
each generated variable at its actual use with the same relevance and
quantity rules as for a written variable. Use the parameter name in
diagnostics without making it a new name in the caller's scope.

Agda 2.8.0 with double checking and agx now accept the instance example
in [synonyms_test.ml](../../agda-oxide/semantics/elab/notations/synonyms_test.ml)
and reduce the conversion by reflexivity. Before the change, agx also
accepted a run-time read of an erased or irrelevant parameter through
a synonym without a trailing instance. Both checkers now reject both
cases. The pinned NatMinusOne base, properties and facade and the two
previously blocked NatMinusTwo experiments check. The five Truncation
roots reach the [square disagreement](0705_square_endpoint_oracle.md).
See the [control](../bench/README.md#pattern-synonym-binders).
