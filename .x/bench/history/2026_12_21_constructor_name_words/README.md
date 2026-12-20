# Compare the first name word of sibling constructors

The change moves standard-library-meta Tactic.Derive.DecEqFast from
the opaque name comparison at line 208 to speculative constraints at
line 273 in an isolated build. This observation adds no coverage by
itself. Agda 2.8.0 and the release checker accept the sibling example
and reject the wrong equality. Native tests also keep unrelated
constructors and copied names opaque.

[Alternating controls](control_5.tsv) check the 35 definitions of
Tactic.ReduceDec at 78c980aef with delayed reflected clauses and
partial field comparison, before and after the name word change.
Each process used the reference evaluator, one job, compact
diagnostics and all three include roots. Mean user time increased
from 4.665 to 4.740 s and maximum RSS from 353,107,968 to 353,484,800
bytes under concurrent load.
