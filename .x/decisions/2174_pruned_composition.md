# Recover a composition after pruning a lossy call

In TypeTopology's lifting algebra proof, the expected equality fixes
a metavariable under a function argument. The surviving parameters
include the two maps. The recorded application of composition still
mentions a carrier that pruning removed, so the call cannot be written
in the solution's scope.

Keep the application when all its arguments fit. After that attempt
fails, permit a retry for an ordinary explicit composition lambda
`λ x → f (g x)` with two captured maps. Charge one step and reopen
the lambda under the same inverse extended with its fresh binder.
Each map and all the arguments it captures must pass the same scope
and occurrence checks. The ordinary type check of the solution still
applies.

Keep this retry local to lossy inference with neither rewriting nor
operand capture active. Reject erased or irrelevant binders, open
transport annotations and tactics. Arbitrary lambda bodies remain
outside this retry.

[Verification and costs](../bench/history/2026_12_16_pruned_composition/README.md)
