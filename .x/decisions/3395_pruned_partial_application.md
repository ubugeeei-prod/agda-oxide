# 3395. Recover a partial application after pruning

For a pruned implicit function, a call to a section can still
include module parameters that are absent from its result.
The result can itself be a partially applied function. Its
arguments carry the dependencies that must survive.

In lossy inference, try the evaluated partial application of a
function with a clause tree under the existing inverse. Reuse
the bounded family traversal, including its node limit and
scope and occurs checks. Preserve the original call when it
already fits. Do not extend this fallback to a bare name, an
opaque declaration, rewriting, operand capture or path mode.

The failure at the reversed equality in
`Ordinals.FailureOfTotalSeparatedness` led to the smaller
section test. The later computation still exhausts the step
limit. The new branch does not establish a package pass. See the
[measurements](../bench/history/2026_12_21_pruned_partial_application/README.md).
