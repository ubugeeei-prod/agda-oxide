# Literal predecessors in Agda Prelude

Release checks of the 130 previously accepted Prelude files produced
identical output including two warnings. Numeric.Nat.Prime progresses
from line 206 to line 219, where a different numeric solution lacks
syntax. No coverage credit for the partial check.

The [controls](controls.tsv) alternate two release builds in ABBA order
on Numeric.Nat.GCD.Properties (77 definitions), twice. A precedes the
change and B includes it. Mean user time was 2.863 and 2.608 seconds.
Peak RSS rose from 106,135,552 to 107,249,664 bytes. The additional
flag costs one word per meta. Other jobs were active, so these samples
do not establish a speedup. Unification, metas, instances, expressions,
quotation, generalization, metaprograms and evaluation tests passed.
