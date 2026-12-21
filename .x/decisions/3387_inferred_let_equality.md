# 3387. Retain the endpoints of a local equality

An inferred let can turn a short application into its
expanded equality type. Checking the use then compares the
expanded endpoints with their original forms. The universal
property of short maps in Agda UniMath repeated this work in
the composition of three local proofs.

For a let in lossy inference, retain the applications in a
completed builtin equality, including an alias already known
to produce that equality. Use the existing signature reader
with its scope fallback. Keep the guards for trials, endpoint
and line reads, faces, capture and rewriting. Keep the
16,384 step cutoff on optional comparisons and the ordinary
budget. An experiment sharing more calls inside one lossy
inspection still exhausted the budget and was discarded.

Will the metric quotient construction itself benefit from
preserving the same endpoints? See the
[measurements](../bench/history/2026_12_21_inferred_let_equality/README.md).
