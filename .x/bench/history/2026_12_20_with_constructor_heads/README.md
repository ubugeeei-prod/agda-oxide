# Check constructor patterns in repeated with clauses

The [warning scan](../../../decisions/2893_with_constructor_heads.md) reached the shared vector predicate in both
`Data/List/Operations/Properties.agda` and
`Data/List/Correspondences/Binary/Suffix.agda`. At `2009c8eae` both
stopped at the first file's projection at 123:51. With this change both
stop in `Data/Vec/Inductive/Correspondences/Unary/Any/Computational.agda`
at 32:6. Neither path contributes a coverage gain here.

The [control](controls.tsv) used two ABBA blocks with A at that parent
and B with the change, on Cubical Mini
`fba95bc9622375fa5920851f13e7492f1adaf36e` with the
[generated imports](../2026_12_19_cubical_mini_list_transport/generated.sha256).
All processes checked Data.Fin.Computational.Closure (45 definitions).
Mean user time was 3.678 and 3.625 seconds, peak RSS 184,614,912
and 184,172,544 bytes. Concurrent checks limit timing comparisons.
Each command used the release build, reference mode, one job,
the manifest source root and the package's warning settings.

Agda 2.8.0 with double checking and the release checker accepted
the [example](../../../../agda-oxide/semantics/elab/options/warning_heads.agda).
The warning, option, declaration and copattern suites passed 263 cases.
