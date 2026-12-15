# 2156. Learn the index before selecting evidence

Cubical Mini's `Foundations/Notation/Adjunction.agda` applies `R # …`
with two local `Funlike ur` witnesses. The checked operand determines
which one fits, but exposing the binder already requires `ur`. A pending
carrier projection in the second component of a local pair also prevents
candidate collection.

Extend the existing oldest-first lookup for earlier projected receivers
to the two domains of a built-in pair. A fresh rigid opens the second
family only to identify the original receiver. Its search still runs
in the saved context. This change alone accepts the single-witness
pair reduction and still fails on the original at 31:68.

When an applied relevant instance still waits, look at its direct
blocking index. Use the ordinary rollback trials over the full candidate
set. A mismatch contributes nothing. A waiting trial, unknown candidate
set, unresolved or projected index, non-nullary constructor or disagreement
prevents sharing. Only a common constructor identifier can leave the trials.
Use transactional conversion to check the assignment. Keep the evidence
obligation and let normal search check it against the remaining operands.
Skip this inference during backtracking and for deferred or generalizing
goals. Existing search, depth and fuel limits apply.

Pinned Agda 2.8.0 accepted the original with `--no-default-libraries`
and `--ignore-interfaces`. Reference, cached, native and projection
checks each accepted 16 definitions with the original library options,
one job and default limits. The aggregate notation module still fails
in `Foundations/Sigma/Base.agda` at 42:18.

All four modes and upstream `--double-check` agreed on six reduced
positives and six negatives including reversed witness order, a fresh
candidate index, wrong operands and duplicate evidence. Duplicates now
report unresolved evidence after exposing the binder. One further
mixed-index example passes upstream and is still refused locally.
The `select-β` equation in `instances.agda` checked in all four modes
and upstream. Lint and the instances, expression, elab and metas suites
passed. See the [matching output controls](../bench/history/2026_12_16_common_instance_index/README.md).
