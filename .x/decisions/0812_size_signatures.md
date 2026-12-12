# Keep inferred size dependencies available to the solver

In agda2hs `Haskell.Extra.Delay`, the constructor at line 23 infers
`y : Thunk (Delay a) ?i` from a projection. Its bound requires
`↑ ?j ≤ ?i`. Freezing the size along with the generalized thunk made
that comparison impossible to settle. Agda 2.8.0 traces with
`-v tc.generalize:30 -v tc.size:40` generalize the thunk and leave the
constrained sizes for the solver, which assigns them ∞.

Exclude inferred size dependencies in pending comparisons from the
inherited parameters. Explicit variable declarations keep their normal
scope. The existing size solver must still check the comparisons.

For a top-level function, default fresh unconstrained Size arguments to
∞ before clause checking. This runs while the signature still has its
typing obligations, before settling a generalized signature can remove
an obligation for a replacement metavariable. The split on `now` in
`runDelay` then sees the actual index. Keep bounded sizes, projected
metavariables, pending equations and local definitions out of this step.
An unrelated bound must not let a clause specialize an open signature
size to a local variable.

Pinned Agda with `--double-check --ignore-interfaces` and the package
flags accepted the original file. The native checker now accepts all
ten definitions. The reduced examples in `sizes_test.ml` agree on
acceptance and rejection, including a local definition that can infer
its size, both directions of an invariant mismatch and a stuck maximum
bound. For a thunk with an explicit arbitrary size, the native diagnostic
is still an unsolved constraint where Agda reports ∞ cannot be below i.

[Paired CLI measurements](../bench/history/2026_12_12_size_signatures/README.md)
use explicit indices to finish the same work in both builds.
