# Pointed equivalences

The [elaboration changes](../../../decisions/1049_pointed_equivalence.md)
take Homotopy.Loopspace at f92da774 through isEquivΩ→ and Ω^≃∙.
Checking the complete file still fails on the composition in
EH-α-refl at line 294. The [504 complete roots](../2026_12_13_truncation/README.md)
stay unchanged.

All four agx modes matched Agda 2.8.0 on five accepted and five
rejected examples. Cases include an unequal pair of path endpoints,
a wrong successor, nested fields at the wrong record, a missing
field and reversed projection results. The reduced pointed map
imports the foundation library. The standalone examples use the
builtins and Agda double checking.

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 6e7a8d36. The output of HITs.FiniteMultiset.Properties
and HITs.S2.Base matched in all [eight pairs](pairs.csv). Median
wall time moved from 970 to 1,005 ms, user time from 920 to 955 ms,
and peak RSS from 130,990,080 to 130,932,736 bytes. Median retired
instructions increased by 0.01% from 7.464 to 7.465 billion. The
504-root verification ran concurrently with both builds.
