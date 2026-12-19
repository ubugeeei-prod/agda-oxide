# Infer the path domain of a composition section

The [composition rule](../../../decisions/2818_suspension_sections.md) restores the 79 definitions of
Cubical.Homotopy.Group.SuspensionMap, previously blocked at 422:34.
Agda 2.8.0 accepted the [identical source](sources.sha256) from
f92da774 with `--no-default-libraries -i .`. Each [release check](integration.tsv)
used a fresh process, one job, compact diagnostics and default limits.
This module was already in the cumulative ledger.

The [ABBA ABBA control](controls.tsv) checked the same 100 definitions
of Cubical.Algebra.Group.QuotientGroup in reference mode under concurrent
load. Mean user time went from 1.3725 s on d83de572c to 1.3825 s.
Peak RSS went from 188,956,672 to 188,563,456 bytes.
