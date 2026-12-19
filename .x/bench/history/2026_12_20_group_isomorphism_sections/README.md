# Infer leading section holes at known function types

The [leading section change](../../../decisions/2817_leading_section_hole.md) restores 75 definitions of
Cubical.Algebra.Group.IsomorphismTheorems after an unsolved argument
at 78:84. The [four checks](integration.tsv) used fresh release processes
with one job, compact diagnostics and default limits. Agda 2.8.0 accepted
the [same file](sources.sha256) on f92da774 with
`--no-default-libraries -i .`. This is a recovery within the recorded set.

The [ABBA ABBA control](controls.tsv) checked 100 definitions in
Cubical.Algebra.Group.QuotientGroup in reference mode. From 1f1cabf9a
to this change mean user time rose from 1.465 to 1.525 seconds and peak
RSS fell from 188,841,984 to 187,875,328 bytes under concurrent load.
