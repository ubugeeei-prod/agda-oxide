# Keep a completed instance by name

The [change](../../../decisions/2897_completed_witnesses.md) keeps the closed definition instead of normalizing
the selected table into the solution. In the unopposed instance test
at depth 14, the minimum reference CLI step budget drops from 32,897
to 540 by binary search. The four evaluators now have a regression
budget of 1,000 at depth 10. Lint and 1,736 focused cases passed.

[Controls](controls.tsv) compare release builds of db7c66809 (A) and
this change (B), one job, reference evaluator, on the pinned logrel_mltt
`Definition/Typed/EqRelInstance.agda`. All eight runs checked its one
definition. Both averaged 0.95 seconds of user time. Peak RSS rose
from 172,539,904 to 173,031,424 bytes. No new file is counted. The
larger `Definition/Conversion/Consequences/Completeness.agda` probe
still hit an external memory guard in subsequent processing.
