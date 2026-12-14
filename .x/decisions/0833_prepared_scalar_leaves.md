# Retain the typed result at each Boolean index

For the admitted unary scalar fragment, specialization has already computed
both results by the time a handle is published. Store both tagged values
in the handle. Calling it selects one existing value. A constant can share
the same value in both slots. Vector preparation can retain its checked
projection alongside the same pair for rebinding. The session still owns
sixteen slots and each handle pins its source revision.

This implements the indexed representation condition in §14.5 of
*Demand-driven checking and JIT language specification v0.1*. A word such
as zero can denote either a natural or a Boolean. Each slot carries its
own tag. Both arms must finish admission, including natural range checks
and the shared visit budget. At a known input only the selected result
needs its host tag constructed. Tests cover colliding word payloads,
overflow on an unselected arm, revision changes and eviction. The existing
dependent tabulation lemma states the model-level selection property.
[Agda model](../../agda-oxide/semantics/jit/runtime/jit.agda)

On the measured mixed-result program, a fresh session, preparation and call
fell from 4.78 µs to 0.111 µs. Retained calls returned an existing value
with zero OCaml heap bytes. Fresh CLI timings varied across the two inputs.
How often applications retain a session or handle remains open.
[Measurements](../bench/history/2026_12_12_scalar_leaves/README.md)
