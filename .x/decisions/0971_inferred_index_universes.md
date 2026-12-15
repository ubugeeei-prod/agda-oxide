# Check index universes when inferred parameters settle

Standard library v2.4 `Effect.Monad.Partiality.All` line 129 declares
`AllW {A} (P : A → Set p)`. The index `A ⊥` and the first constructor
both depend on the unknown universe of `A`. The second constructor's
`AllP P` fixes it to `Set a`.

Use the [header metavariable range](0616_untyped_data_parameters.md)
as the deadline for the [without-K index check](0484_without_k_sort_and_termination_restrictions.md).
Headers checked immediately still check their indices immediately.
For a deferred header, finish its metavariables, instantiate the original
parameter telescope and check every index against the datatype sort.
Reject attempts to complete a datatype as a record or vice versa so
a split declaration cannot take the wrong completion path.

Check constructor sorts as before. If a comparison fails with an open
level and the datatype's header is deferred, retain the sort and source
token locally. Retry each such comparison once in source order when
the header settles. Any remaining mismatch is an error. This introduces
no new level assignments.

Agda 2.8.0 double-checked the original module with `--ignore-interfaces`
and the [index recovery law](../../agda-oxide/semantics/elab/datatypes/datatypes.agda).
All four agx modes checked those files (82 and 139 definitions), direct,
separate and mutual declarations. Agda and agx rejected an oversized
field, a large index without K, the polymorphic example missing its
second constructor and both header kind mismatches. With K the large
index was accepted. See the [tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
and [paired controls](../bench/history/2026_12_13_inferred_index_universes/README.md).

An adjacent case is still open. Agda accepts
`data D {A} (x : A) : A → Set where c : D x x` without K. Here only
the upper bound constrains the level. agx still rejects it, now with
an unsolved metavariable. Inferring a level from an inequality is a
separate change.
