# Universe constraints in variadic composition

Release A (2de9ff8a8) and B ([open joins and predicate sorts](../../../decisions/2613_variadic_levels.md))
checked the same [189 Cubical Mini paths](../2026_12_19_imported_displays/current.txt)
with identical definition counts. The reference checks used one
job, compact diagnostics, the package src root and default limits.
The first error in Meta.Variadic moved from line 95 to 116 with
open joins and to 118 with predicate sorts. No path is added.

The [alternating controls](controls.tsv) ran Foundations/Equiv/Fibrewise.agda
in fresh processes with those settings. Each checked 34 definitions.
Both mean user CPU times were 0.72 seconds at 0.01 second resolution.
Peak resident sizes were 71,598,080 and 71,565,312 bytes. Other
workloads ran concurrently. The native tests passed 353 unification,
140 meta, one level differential, 137 instance and 154 expression cases.
