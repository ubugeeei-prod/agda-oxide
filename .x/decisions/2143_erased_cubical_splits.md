# Split a live line in erased cubical mode

[The erased declaration rule](2140_erased_cubical_lines.md) checks
a single path with fixed datatype parameters. The old full cubical
split guard prevented a consumer from treating arbitrary imported cells
as live arguments. It also blocked the elimination principles of
[Kitcat's circle](https://github.com/biocini/kitcat/blob/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37/src/HData/Circle/Base.lagda.md)
and join.

Store the declaring mode in the existing higher inductive table. Both
[import snapshots](../../agda-oxide/semantics/elab/driver/elab_session.ml)
copy this table. A provider checked under `--cubical` may declare
higher cells and its definitions can be erased in the consumer, as in
[Agda 2.8.0](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Monad/Signature.hs#L828-L858).
Require an erased cubical provider for the new split.

Accept a direct, relevant, live argument with no pending boundaries.
Require the datatype and every constructor to be live, charging one
step per constructor. Reuse the existing path cases to retain each
field's binder quantity, add a fresh coordinate and check coverage and
both face equations. A branch can supply an erased field to an erased
position while using that field as a live argument remains an error.

[Replays and cost](../bench/history/2026_12_16_erased_cubical_splits/README.md)
include a changed provider, both caches and an erased payload. How to
handle a whole erased constructor in a mixed split remains open.
