# Preserve family arguments when pruning a function type

The [ABBA controls](controls.tsv) compare release `fe50fa244`
(`tt332n`) with the change at `4b1c3f31a` (`tt335n`).
The intervening commits record coverage. Both builds ran the
reference evaluator with one job, compact diagnostics, default
limits and `OCAMLRUNPARAM=o=35`.

All diagnostics matched. Both checked 399 definitions in
`Locales.PerfectMaps` and 810 in `Locales.PatchLocale`. Mean user
time went from 1.430 to 1.425 s and from 2.645 to 2.655 s respectively.
Peak RSS fell by 507,904 and 1,097,728 bytes. The three small
transport controls kept the same peak RSS. The undetermined
witness cost 0.02% more retired instructions.

## Directedness

For a diagnostic control take lines 1 through 123 of the pinned
`Locales/PatchProperties.lagda` and change only the module name to
`projected_predicate`. Keep the project descriptor and source imports.
The baseline stopped at line 93. All four candidate modes checked
614 definitions. Agda 2.8.0 accepted this prefix too.
The unmodified input still reaches the step limit in
`BasisOfPatch`, so this result adds no coverage.

Release lint, 2,504 named cases and 30 module system HIR comparisons
passed.
