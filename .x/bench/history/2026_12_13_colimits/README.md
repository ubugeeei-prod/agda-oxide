# Colimit constructors and finite quotients

[697 previously checked files](../2026_12_13_cardinality/README.md)
and these five give a lower bound of 702 of 1,257 (55.85%) on Cubical
f92da774. For each original file run
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/PATH`
with the reference evaluator and default limits.

| Path under Cubical | Definitions |
| --- | ---: |
| HITs/Colimit/Base.agda | 35 |
| Data/FinSet/Quotients.agda | 32 |
| Data/FinType/Sigma.agda | 10 |
| Data/FinType/FiniteStructure.agda | 14 |
| Experiments/CountingFiniteStructure.agda | 18 |

All four evaluators checked [Colimit.Base](../../../decisions/1106_function_line_constructors.md).
Agda 2.8.0 accepted Colimit and the finite set import group.
Ag2O stopped at Examples line 58, Reachability line 188 and the
Combinatorics resource limit. These files do not count.

## Equal-output controls on Apple Silicon

Repeat the [finite induction procedure](../2026_12_13_finite_induction/README.md#controls-on-apple-silicon)
on 85314a57 and both changes together. Each build checked the same
52 and four definitions. The [eight alternating pairs](pairs.csv)
after warmup give these medians under concurrent load.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 85314a57 | 0.905 | 0.87 | 131,055,616 | 7,654,056,000 |
| Both changes | 0.92 | 0.88 | 130,973,696 | 7,657,625,762 |

For the constructor control compare e957ff7b against that revision
with the function path change from 95694e46 and the trailing field
rule. HITs.Pushout.Base checked 48 definitions in one pair. Wall time
rose from 27.38 to 27.60 s, user time from 26.92 to 27.08 s and peak
RSS from 2,113,748,992 to 2,153,463,808 bytes. The reduced Colimit
control imports Graph.Base, supplies the source explicitly in both
compCoconeMor calls and ends at uniqColimit. Both checked 24 definitions.
Across six alternating pairs median wall time stayed at 0.24 s, user
time moved from 0.225 to 0.22 s and RSS from 51,937,280 to 51,953,664 bytes.

For [function indices](../../../decisions/1107_nested_function_indices.md)
start with [transport v1](../2026_12_13_cardinality/transport.md)
and nested fields. Rename Quotients to quotient_control, inline the
library options and supply `{A = (X .fst → Bool) ≃ Fin (2 ^ card X)}`
at line 89. Both checked 32 definitions. In one pair wall time rose
from 39.33 to 42.27 s, user time from 38.59 to 40.88 s and instructions
from 398,089,183,992 to 398,173,584,184. RSS fell from 2,355,625,984
to 2,353,692,672 bytes. These changes extend checking at a small cost
in the combined control.
