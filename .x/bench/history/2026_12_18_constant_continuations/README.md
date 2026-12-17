# Compare constant continuations in rewrite patterns

Repeat the [Calf controls](../2026_12_17_guarded_proofs/README.md)
with pinned release builds of 918c3e637 (opaque) and the new comparison
(constant). Both ABBA groups checked identical results.

The [first group](controls.tsv) took 0.48 and 0.50 seconds before, 1.26
and 0.49 after. The [repeat](repeat.tsv) took 0.50 twice before, 0.49
and 0.50 after. Peak RSS across the groups was 89,931,776 bytes before
and 89,538,560 after. The first candidate took longer in elapsed time.
