# Reflecting the written target of a clause

Release builds `macroCopy` (b0bceeef8) and `holeFinal` ran the same four
agda-prelude controls as the [functor measurements](../2026_12_18_local_functor/README.md).
Output matched in both the [initial run](controls.tsv) and [repeat](repeat.tsv).
Both used 0.34 to 0.35 s user CPU. The first changed process took 0.79 s
wall time and the others took 0.36 to 0.38 s. Peak RSS rose from 55,853,056
to 56,066,048 bytes.

Numeric.Nat.Properties now checks the zero branch of sub-less. The successor
branch still needs a goal involving an index solved by an equality pattern.
