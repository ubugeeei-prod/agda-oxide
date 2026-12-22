# Keep instance candidates waiting on contextual pair levels

At line 260 of TypeTopology's `Ordinals/Exponentiation/Paper.lagda`,
checking the carrier of a subtype compares it with a dependent pair.
Its two levels are still open. The generalized signature applies
each level hole to all six local variables. Treating those applications
as rigid discarded the only waiting `Underlying` instance.

In lossy inference allow the same pending classification as for bare
level holes when a binary join consists of distinct, fresh, nonfrozen
holes on the full rigid context. Require zero offsets, at most 64
binders, no kept goals, no paths, no operand capture and no rewriting.
This changes when a candidate can wait. It never chooses the level
arguments or bypasses a candidate check.

The regression uses a three-variable context and a field of a class
over a dependent pair. The baseline reports no instance. All four
release modes now check the 13 definitions. Exchanging the arguments
of the relation still rejects the reflexivity proof. Agda 2.8.0 accepts
the positive case and reports unequal terms for the negative case.

The pinned reference run now reaches the checking limit with
`OCAMLRUNPARAM=o=25`. The paper remains outside the package count.

See the [control measurements](../bench/history/2026_12_22_contextual_join_candidates/README.md).
