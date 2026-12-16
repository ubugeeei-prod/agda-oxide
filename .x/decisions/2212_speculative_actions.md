# Bound speculative type-checking actions

Agda's `runSpeculative` takes a computation returning a value paired
with a Boolean. A true flag keeps the action's changes. A false flag
returns the value in the previous checking state. A nested commit
remains subject to rollback by its caller.

Use the kernel's nested solution trail for assignments, new metas and
delayed equations. Share a checkpoint with `catchTC` for the elaborator
queues, size checks, open sort markers, holes, reflected placeholders,
written unquote terms, captured operands, warnings and trace. A failed
action restores the checkpoint as well. Check the action's own equations
and obligations before reading its flag. The state can only be kept or
discarded once all of them have settled.

Reversible actions cannot allocate declarations, fresh names or pattern
lambda auxiliaries because the trail does not own global definitions.
Only constructor trees and literals without metavariable keys can leave
a discarded branch. Inspect raw fields to avoid observing a temporary
solution as permanent data. A closure may retain branch state, and a
reflected meta index may be reused later. Both remain unsupported.

Charge nested calls to the depth limit and each result node to the step
budget. Discarding state never replenishes fuel. The Agda model proves
commit, nested rollback and exhaustion for a single mutable slot. The
executable reflection example and [native checks](../bench/history/2026_12_16_speculative_actions/README.md)
exercise the interpreter separately.
