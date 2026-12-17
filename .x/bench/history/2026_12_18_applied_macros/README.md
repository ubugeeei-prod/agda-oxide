# Preserving macros across module application

Release builds `fieldFinal` (95f5a8e8c) and `macroCopy` checked the four
agda-prelude controls from the [functor measurements](../2026_12_18_local_functor/README.md).
Both the [first run](controls.tsv) and [repeat](repeat.tsv) had identical
output. User CPU ranged from 0.34 to 0.35 s before and 0.34 to 0.36 s
after. The first changed process took 0.82 s wall time, all others 0.36
to 0.39 s. Peak RSS reached 56,016,896 and 55,902,208 bytes respectively.

Numeric.Nat.Properties now invokes the re-exported auto macro at line 11.
It still stops when the tactic inspects a withheld goal. No change to the
package count follows from this check.
