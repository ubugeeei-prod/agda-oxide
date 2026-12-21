# Share completed applications during polarity analysis

The [ABBA controls](controls.tsv) compare release builds at
`ab51920a3` before (`v297o`) and after (`v298n`) the change.
They use reference evaluation with one job, default checker
limits, compact diagnostics and `OCAMLRUNPARAM=o=35`.

The [matching calls](../2026_12_21_exposed_lossy_calls/README.md)
and dependent pair examples check 504 and 486 definitions. Swapping
the last pair or claiming the wrong equality retains the original
error. The negative equality control adds 32,768 bytes of mean peak
RSS. The 399 definitions of PerfectMaps took 1.430 and 1.435 s mean
user time. TypeTopology.FailureOfTotalSeparatedness checked 115
definitions in 1.255 s mean user time on both builds. Mean peak RSS
rose from 116,768,768 to 117,686,272 bytes.

The regression shares each argument twice for fourteen levels.
The original domain case exceeds the 12,000 step test bound.
All three masks now fit that bound in all four evaluators.

## Ordinal probes

At `o=25`, both builds run out of steps on Exponentiation.Supremum
in isolation. With 4,096 slots after 256 applications, peak RSS
rose from 817,364,992 to 911,589,376 bytes. With 1,024 slots after
1,024 applications it was 800,718,848 bytes. User time was 45.41,
45.23 and 44.88 s respectively.

Ordinals.FailureOfTotalSeparatedness stopped during the comparison
in `τ-lemma₂` on the original build. The modified checker reached
the later import of Supremum. User time rose from 10.62 to 121.81 s
and peak RSS from 235,225,088 to 927,449,088 bytes on different work.
With the changes through `3f25c1b4b`, the combined release reached
BrouwerCodesInterpretations at 351:35 in 118.28 s user time.
None of these incomplete runs adds coverage.

The combined build passed the lint alias, 1,579 named cases and
30 module system HIR comparisons.
