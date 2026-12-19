# Stop a transparent alias at an excluded function

The [alias rule](../../../decisions/2771_restricted_alias.md) removes the unsupported reduction at
Structures.FinSet:154. A subsequent diagnostic build reached the
nested function instance for bishop finiteness. A reference run
of the initial implementation was stopped at 98.64 seconds and
31,680,430,080 bytes peak RSS while constructing evidence.
Structures.FinSet remains uncounted.

[ABBA ABBA](controls.tsv) compares 0b6a7c7b1 (A) to this change
(B) on Data.Quotient.Set.Properties. All fresh one-job reference
release processes checked 18 definitions at default limits. Mean
user time changed from 2.765 to 2.735 seconds and maximum peak RSS
from 186,269,696 to 186,138,624 bytes. Some runs overlapped local
compilation. The ten focused elaboration suites passed.
