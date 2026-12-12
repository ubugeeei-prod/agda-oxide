# Favor indexed vector length for the next runtime JIT experiment

We tested two ways of removing work described by *Demand-driven checking
and JIT language specification v0.1*, sections 13, 14 and 22. The first
executes a known sequence of kernel reductions during checking. The second
uses a checked index as the result of a pure runtime computation. Both
trials used the existing OxCaml interpreter as the reference and preserved
the production defaults.

A field projection after a chain of binders occurs 7.38 million times
while checking Data.Bool.Solver. Bypassing the temporary environment saved
810 MB with a fixed recognizer. A 256-slot compiled-plan table saved 740 MB.
The fixed path won four of nine solver process pairs and the planned path
won three. The three-root check and edited-document diagnostics also failed
to show a consistent latency benefit. Keep the reference evaluator as the
default. A dedicated dispatch experiment would need to account for the cost
paid by functions that miss and demonstrate an end-to-end gain over the
fixed recognizer. Adopting either kernel fast path would extend the trusted
evaluator implementation.

The vector program spends work building an intermediate spine and calling a
total subtraction on every element before traversing the result for its
length. The checked vector index already determines that length. A
structural HIR recognizer can omit both traversals on a validated input,
including an empty vector. At 1,024 elements a retained packed scan took
280 ns and reading the index took 8.8 ns. With a fresh process, source
check and one call, the median paired saving over generic execution was
5.9%. The specialized route won 24 of 25 pairs. On an empty vector,
preparing the plan from checked source cost more than interpreting once.

Keep the prototype as a reproducible experiment. Prioritize shape-preserving
operations on validated indexed inputs for runtime work. A general map rule
still needs evidence for the element function's effects, termination,
representability, and observable resource behavior. The present recognizer
accepts a bounded shape, pins the checked snapshot and conservatively falls
back. The source theorem and the executable comparisons cover different
obligations. Coverage of other real programs and the frequency with which
they reuse validated inputs remain open.
[Workloads, controls and replay](../bench/history/2026_12_12_projection_and_vector_length/README.md)
