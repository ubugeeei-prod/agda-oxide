# Inspect retained calls with long argument lists

Compare release executables on `4f94bf2b6` (uq219l) and
this change (l69p1). On TypeTopology's
Locales.Compactness.CharacterizationOfCompactLocales, the reference
checker exhausted its budget before this change. It checked 464
definitions afterwards. The respective user times of 25.14 and
8.91 s and peak RSS of 264,994,816 and 231,096,320 bytes describe
different outcomes.

For [equal-output ABBA controls](controls.tsv), use one reference
job, compact diagnostics and default checker limits. PerfectMaps
checks 399 definitions. Mean user time decreased from 1.540 to
1.475 s and peak RSS from 151,470,080 to 150,994,944 bytes.
SpectralityOfOmega checks 398 definitions. Mean user time increased
from 2.375 to 2.390 s and peak RSS dropped from 197,263,360 to
195,362,816 bytes.

Lint and 2,424 named cases passed on the initial integration. All
30 accepted module system HIRs matched. Rechecking the merged
unification suite on `a66722eaa` passed 387 named cases including
both sets of additions. In the direct test, comparing
completed calls takes fewer than 96 steps in either direction.
Unfinished calls still use the full comparison. An ignored implicit
argument remains unsolved and no equation is postponed.
