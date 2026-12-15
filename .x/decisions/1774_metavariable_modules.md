# 1774. Separate typed metavariables, solutions, and declaration settlement

Keep the `Metas` entry points. The checks module owns metavariable
creation, erasure checks, and hidden evidence. The solutions module
checks a candidate at its expected type, refines records and
projections, and processes solution obligations and function sorts.
The original module settles pending work and finishes declarations.

The existing Agda examples for inferred domains and irrelevant
evidence sit with the checks. The eta and path assignment models sit
with the solutions. The original proof module re-exports the moved
names. Agda 2.8.0 passes all three files with `--double-check`, and
Agda Oxide checks the same total of 173 definitions.

Keep the `metas_test.exe` entry point and align the two companion
test basenames with the source and proof modules. The native meta,
instance, and expression tests preserve ordered output for all
311 named cases. The pinned build, `@fmt`, and `@lint` pass.
The longest OxCaml source is 529 lines and the longest Agda file
is 288 lines.

The [package replay and measurements](../bench/history/2026_12_15_metavariable_modules/README.md)
record the results and cost of both placements of the solution-type
check.
