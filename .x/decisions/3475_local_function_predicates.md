# 3475. Preserve predicates in inferred local function types

The inferred type of a local continuity proof in
`DomainTheory.BasesAndContinuity.StepFunctions` expanded proofs
throughout the domain of a function. When a nested where binding
already exposes a function type, reuse let quotation under the
existing lossy inference policy for local record parameters.
Keep calls in the domain and codomain. Leave outer aliases,
shadowing, trials, opaque blocks and face checks on their
existing paths.

The regression recovers a bundle from a function on a named
predicate and checks the result by reflexivity. Both a bare
carrier and an expanded predicate still leave the bundle label
undetermined. Where is the remaining work in the bilimit? See the
[measurements](../bench/history/2026_12_22_local_function_predicates/README.md).
