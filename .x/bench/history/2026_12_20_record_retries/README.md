# Bound the search for retries in local record solutions

The [record retry rule](../../../decisions/2872_record_retries.md) reduces the minimum passing budget
for NestedRetry from 32,948 steps on 44e807b70 to 1,497 with the
change. These are binary searches in the pinned OxCaml release
checker using the reference evaluator. The fixture in metas_test.ml
binds a nested value, a depth and a function building a tree.

Agda 2.8.0 with double checking and all four modes accept the depth
fixed by the witness and reject an unconstrained depth. Each mode
also reports exhaustion at 100 steps. Lint and 1,021 named cases
passed.

[Alternating checks](controls.tsv) covered the 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda in reference mode with
one job and compact diagnostics. Mean user time increased from 3.290
seconds on 44e807b70 (A) to 3.325 seconds (B). Peak RSS increased
from 314376192 to 314933248 bytes. Other checks ran concurrently.

Both UniversalProperty and PinSn on upstream f92da774 still
exhausted their default step budget. A sample of the former now
shows argument conversion after the record check. PinSn peaked
at 1608794112 bytes. An earlier variant applied to all records
was stopped at 11787632640 bytes in function transport.
No coverage entry was added.
