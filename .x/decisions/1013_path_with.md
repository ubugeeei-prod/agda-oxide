# Carry path endpoints through ordinary with-abstraction

Cubical.Axiom.Omniscience proves equality of functions by splitting on
`P x` and its proof after binding the path coordinate and argument
`x`. A with-function used to start with no path obligations. The old
guard rejected the whole clause.

Allow ordinary relevant with-items only when every path coordinate
remains outside the dependencies of the items and their types.
Retain the restrictions on rewrite, inline patterns and named equations.
Apply each endpoint to later arguments before abstraction so the
endpoint `P` becomes `P x`. Abstract both faces with the same sequence
of substitutions and the same permutation as the target.

Evaluate each transformed face with the original call arguments.
Require conversion back to the original face before checking the
branches. Remap the interval slot and keep the boundary in the
auxiliary problem. Subsequent endpoint checks apply only newly
exposed arguments. The cutoff includes defined slots representing
parent patterns. In particular a reconstructed point constructor must
never become an extra argument to its already applied endpoint.
Keep inherited boundaries out of further higher inductive case splits.

Agda 2.8.0 with safe double checking and agx agree on three controls
and four errors. One function path uses a later argument and both
possible wrong faces are rejected. Two segment eliminators split on
an unrelated Boolean once or twice. Both reject a changed value on
the edge. Dependent splits such as `with p i` still fail explicitly.

[Package results and matched timings](../bench/history/2026_12_13_path_with/README.md)
separate the endpoint checks from the remaining termination problems.
