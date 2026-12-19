# Infer a membership predicate before a transport tactic

The [predicate change](../../../decisions/2819_ideal_membership.md) restores 169 definitions of
Cubical.Algebra.CommRing.Ideal.Base at f92da774. Previously `solve!`
failed at 84:35. The [four modes](integration.tsv) used fresh release
processes with one job, compact diagnostics and default limits.
Agda 2.8.0 checked the [same file](sources.sha256) with
`--no-default-libraries -i .`. The cumulative count stays unchanged.

The [ABBA ABBA control](controls.tsv) checked the 100 definitions of
Cubical.Algebra.Group.QuotientGroup in reference mode. Mean user time
changed from 1.3825 s on 709ea0aca to 1.3525 s and the largest RSS
from 188,628,992 to 188,137,472 bytes under concurrent load.
