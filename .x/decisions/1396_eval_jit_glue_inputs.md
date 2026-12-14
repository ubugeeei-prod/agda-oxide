# Guard the inputs to a repeated Glue opening

[The first opening plan](1395_eval_jit_glue.md) required every cell in
the source closure and at least the depth headroom of the observation.
The [Woset survey](../bench/history/2026_12_15_eval_jit_inputs/README.md)
found two reasons to revisit this. The same reduction recurred deeper
in a conversion. Separately, even some syntactically live captures
could change without affecting an observed path reduction.

## Select inputs after a completed reduction

Keep this in [EvalJIT](../../agda-oxide/jit/eval/glue.mli) under the
TrustedEval discipline of `dependent-jit-language-spec-v0.1.md` §§14.3–14.7
and 22. The evidence comes from the current checked globals, solution
state, live operands and the successful outcome of the opening. Keep the
kernel's ordinary path rule, the installed checker and RuntimeJIT unchanged.

Guard the union of source reads and residual bindings. A cell can be
absent from the syntax yet supply the level, type or another branch
input by alias. Compare cells by identity. A changed wrapper requires
a stronger observation. For the checked path eliminator at a fresh
interior point, a result headed by Glue through an identity lambda rules
out the stuck eliminator. This identifies the evaluated operand. The
level, family and endpoint terms were skipped. Exclude the adjacent
variable case that takes a different application path.

- A projection of a rigid blocked copattern with one bare rigid argument
  runs the same auxiliary on that argument. Confirm the field and
  checked head. Reject a changed receiver if it supplies a residual
  binding or is used anywhere else in the computed path.
- An underapplied global given the fresh point receives its argument
  values in order. When the observed argument cells coincide with the
  entire branch input list, guard the head and every application and
  rebuild the environment from the current spine. This also covers a
  last argument with no separate source slot.
- Preserve the capture witnesses needed by `Eval.glue_inputs`. Decline
  an unsupported binding. Each hit still charges the observed prefix
  and runs both residual selections with the current base. A miss has
  no effects. Suspended operands would need a new effect audit before
  these inspections could be used.

Keep one direct-path entry alongside two computed openings. Refreshing
the most recent computed body of the same arity keeps the other entry
available. The trial with two shared entries lost hits through eviction.
Dispatch examines at most two entries. The source and application bounds
are 48 syntax nodes, 16 cells and eight arguments. Discovery searches at
most 16 slots per branch input. Ignored cells are absent from the guard,
though selected values can still refer to large environments.

## Respect depth and cost

The optional depth witness bounds the absolute peak from entering the
opening until the application and force complete. Subtract the entry
depth to obtain required headroom. The private driver updates the mark
on each new high point of `Term.enter` and restores the hard ceiling on
both exits. A new visit must still have enough fuel and depth. Without
a valid witness keep the original headroom requirement. A witness that
underestimates nested depth would be unsound, so observation remains
part of the trusted driver.

On 100M steps the combined policy skipped 164,791 openings, up from
128,544. The depth witness added 6,497 to selective inputs alone.
Instructions fell 0.25% against the earlier plan. The file still reached
the step limit. Other roots saw small instruction increases against the
earlier plan. Keep observation private. Can an inexpensive admission
rule screen out scopes with no reuse before enabling depth observation?

The [Agda model](../../agda-oxide/jit/eval/glue.agda) proves that
agreement at selected locations suffices to reconstruct the inputs
under an exact charge. The [tests](../../agda-oxide/jit/eval/glue_test.ml)
exercise acceptance, rejection, depth and resource exits. Differential
checks cover the observed reductions on three Cubical roots. Proving
that the recognizer always obtains those witnesses remains open.
