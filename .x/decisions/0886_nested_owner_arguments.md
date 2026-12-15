# Recover the owner arguments across a nested point split

In the second clause of `rec2` in Cubical's
`HITs/PropositionalTruncation/Properties.agda`, the first truncation has
already matched a point. Its field is available to the clause body.
At either endpoint of the second truncation's path, a recursive call
takes the refined first point and the chosen endpoint. Reversing the
entire environment would supply the point's field as an extra argument.

Extend the slot model in [clauses.agda](../../agda-oxide/semantics/elab/clauses/clauses.agda)
with `NestedOwner`. The slot list consists of the exposed arguments,
newest first, followed by the free prefix in descending order. Looking
up each slot at index `level - 1 - slot` and prepending its value gives
the call order. Each new argument extends this selection. Each field
extends the environment while preserving the previous selection.

The path split still targets the newest exposed argument, as in
[decision 0695](0695_recursive_path_splits.md). The `nested` theorem
substitutes an arbitrary endpoint after a point split, preserving the
refined point and skipping any number of fields from either branch.
The `rec2` instance checks the order with a free variable. A separate
proof rules out reversing the entire environment even for equal values.

Agda 2.8.0 with double checking and agx checked the safe specification.
The model takes the refined values and the chosen endpoint as inputs.
The elaborator's refinement, boundary comparison and termination checks
remain separate obligations.
