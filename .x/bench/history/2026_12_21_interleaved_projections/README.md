# Keep earlier projections visible in interleaved copatterns

The [reference ABBA control](controls.tsv) compares releases
at `2794ab137` without (cpbase) and with (cp1) this change.
Instances.BinProduct.Redundant.Assoc.ToRight checked the same
32 definitions with the documented Cubical `f92da774`
dependency and default checker limits. Mean user time went
from 6.780 to 6.990 s and peak RSS from 415,186,944 to
414,973,952 bytes. Mean elapsed time went from 10.395 to
7.700 s with a slow last baseline under changing load.

The other orientation, ToLeft, failed at 41:41 on the baseline.
The candidate checked its 32 definitions with all four evaluators.
Agda 2.8.0 and the checker agreed on three positive and seven
negative reduced cases, including incomplete coverage and a
recursive sibling. A positive case with the inner declarations
out of order remains unsupported.

The isolated run passed lint and 332 cases. Combined with the
refined argument change on `91a5b1950`, lint and 1,170 cases
passed. That release and Agda 2.8.0 with double checking
checked all 69 definitions in the copattern examples.
