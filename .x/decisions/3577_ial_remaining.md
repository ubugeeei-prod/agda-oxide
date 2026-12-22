# Account for the remaining Iowa Agda Library inputs

Keep all 91 IAL roots in the inventory. With the [two explicit
roots](2403_ial_huffman.md), Agda 2.8.0 rejects each of the 12
outstanding files. The four release evaluator modes also reject all
12. See the [per-file results](../bench/history/2026_12_22_ial_remaining/results.tsv).

Library discovery would stop at the two package descriptors. A
source-only copy with implicit root selection also admits both files
under `cruft`. Use [explicit root checking](1406_explicit_module_roots.md)
for the comparison. Neither alternative measures the pinned corpus.
The diagnostic for the shadowed `int` still differs from Agda's.
Can it identify the other file without changing search precedence?
