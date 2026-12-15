# Separate spine inspection and bounded read evidence

Move the comparison mode, shared capture matching, inspection budget,
and bounded lambda evidence table into Unify_spines. Conversion still
uses the same probes with the same local modes and fuel accounting.
The inner recursive comparisons stay together to preserve their measured
instruction count.

The focused execution passed all 252 native cases with identical named
output. Pinned Agda 2.8.0 checked the spine specification. Allocations
matched in 65 sampled cases, and interleaved samples of the native suite
retired the same number of instructions within observed variance.

[Measurements](../bench/history/2026_12_15_unify_spines/README.md)
