# Bind an erased proof variable in a rewrite pattern

Repeat the [four Calf controls](../2026_12_17_guarded_proofs/README.md)
with the pinned release builds of 38e4f8b9b (prune) and this change
(proof). Each ABBA group produced identical results.

[First run](controls.tsv) wall time rose from 0.49 and 0.50 seconds to
1.19 and 0.49. Peak RSS rose from 89,325,568 to 89,751,552 bytes.
A [repeat](repeat.tsv) with the same binaries took 0.48 and 0.48 seconds
before and 0.48 and 0.47 after, with 0.43 seconds user time throughout.
The slower first observation did not recur.
