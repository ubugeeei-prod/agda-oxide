# Close dependent pair lines over their captured values

[Decision 1380](1380_universe_lines.md) avoids expanding independent
proofs in a universe composition. Sampling the next stage in both
smash product coherence laws showed the same expansion in
`transport_second`. The fresh variable can occur anywhere in a
closure's environment. Closing only the newest capture left most
of that work unchanged.

Reuse the line builder for the dependent second projection. Reconstruct
a closure by abstracting over its environment, then supply the values
from oldest to newest. This restores each de Bruijn index before the
body or any binder annotation is read. A Pi's domain goes outside the
environment and is referenced by its length. A constructor's field list
stores the newest argument first, so rebuilding uses a right fold.
No capture is erased. The ordinary path remains available to each
caller, including the original projection readback in lossy mode.

Bound a reconstruction to 256 visits, 40 entries per environment and
eight fields per constructor, in addition to the previous depth, spine
and capture limits. Beyond these limits the evaluator reads the original
value. The kernel tests compare both readings across all four modes,
including a dependent domain, a tactic, open universe levels and a
constructor field. A 41-entry environment exercises fallback.

The [measurements](../bench/history/2026_12_14_pair_lines/README.md)
show the savings on Hexagon. Pentagon still exhausts the step budget.
Larger bound caches and skipping unused bindings did not resolve that
failure in experiments and are excluded. How much of the repeated
bound search can be shared within a single line remains open.
