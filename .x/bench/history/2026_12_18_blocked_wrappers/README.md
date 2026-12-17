# Comparing distinct wrappers of one recursor

Two release builds checked Cubical f92da774's Algebra/Group/GroupPath
and Homotopy/Group/Base together in fresh processes. Reference mode,
one job, compact diagnostics and the default budget produced identical
output (127 and 225 definitions). The [first](controls.tsv) and
[second](repeat.tsv) runs alternate the parent implementation
(`inferProj`, 1312624c7) and `twoHeads` in ABBA order. Wall times
overlap at 19.26–21.02 s before and 19.32–19.60 s after. Peak RSS
reached 1,132,068,864 and 1,141,751,808 bytes respectively. Instruction
counts overlap. These runs do not establish a speedup.

For a separate diagnostic, copy lines 1–281 of Homotopy/Group/Join
to Test.agda, renaming only the module to Test and retaining the
library flags. The parent fails at line 270. Agda 2.8.0 and all four
new modes accept the 44 definitions. The unchanged Join file passes
Agda but reaches the default budget in reference mode. It is excluded
from the count. The full Algebra/CommRing/BinomialThm regression
still passes with 69 definitions in reference mode.
