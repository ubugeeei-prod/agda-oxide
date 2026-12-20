# 3013. Preserve the original opaque block through module copies

An applied module adds forwarding definitions. Giving a copy the
surrounding opaque seal can hide the requested definition and let a
grant unfold unrelated definitions. Keep the original seal on the
forwarded declaration. Clear the ambient opaque block only while
inserting the forwarding function and restore it on every exit.
Keep the [abstract rules](0486_abstract_and_opaque_definitions.md) unchanged.

Two positive and six negative examples agreed across Agda 2.8.0
with double checking and all four modes, including grants through
renamings, sibling blocks and the use of a copy after leaving a block.
Do other kinds of imported names require the same handling? See the
[measurements](../bench/history/2026_12_21_copied_opaque_grants/README.md).
