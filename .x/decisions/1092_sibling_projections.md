# Infer a sibling field from a record parameter

In `?m p q p.snd q.snd = p.fst`, neither extra argument supplies the
requested field. Use the unique bare occurrence of the source record.
Check that each observed field belongs to the same eta record, has a
different field number and is relevant. Keep the existing checks on
the reconstructed candidate.

The tests swap the source slots and exclude observing the requested
field or relying on a record without eta. The `SiblingInputs` example
in [unify.agda](../../agda-oxide/semantics/core/unify/unify.agda) also proves
the inferred result by reflexivity. Agda 2.8.0 and all four agx modes
accepted it. The original FinSet.Base passed 19 definitions at the
default limit. See the [replay](../bench/history/2026_12_13_lattices/README.md).
