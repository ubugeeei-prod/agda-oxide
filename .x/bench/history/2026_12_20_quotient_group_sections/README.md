# Infer a section with one explicit hole before its path

The [section change](../../../decisions/2816_section_hole.md) restores all 100 definitions of
Cubical.Algebra.Group.QuotientGroup after a refusal at 59:73.
This module already belongs to the 1,032 recorded files. Agda 2.8.0
accepted the [same file](sources.sha256) with `--no-default-libraries -i .`
on Cubical f92da774. The [four runs](integration.tsv) used fresh release
processes, one job, compact diagnostics and default limits.

The [ABBA ABBA control](controls.tsv) compared 9d57e1170 and this change
on Cubical.Algebra.Group.Properties in reference mode. Each run checked
36 definitions. Mean user time moved from 1.035 to 1.010 seconds and
peak RSS from 167,002,112 to 167,346,176 bytes.
