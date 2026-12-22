# Classify all nine pinned System F sources

The [full inventory](../bench/history/2026_12_22_cast_deterministic/projects.tsv)
retains **0/9 (0%)**. Agda 2.8.0 rejected all nine files under every
[required configuration](3579_agda_accepted_coverage.md). The second
rate is undefined because there are no accepted files.

Use separate fresh exports of System F `ea262cf77` and standard-library
`2a5a0dec0` for each configuration. Run one Agda process per file.

- From `system_f/src`, use `--no-default-libraries --library-file=../../libraries`
  with the absolute path of the pinned standard library descriptor in
  `libraries`. This directory contains the project's `.agda-lib`.
  Starting in the parent misses it and gives spurious module name errors.
- From `system_f`, use `--no-libraries -i src -i ../standard_library/src`.
  The manifest specifies no flags, so this covers both explicit runs.

The first error had the same location and kind in both runs. Each
process exited 42. The three missing modules are absent from the
pinned standard-library source tree.

| Input under src | First failure |
| --- | --- |
| PartialityAndFailure | Missing Category.Monad at 7.1 |
| README, SystemF/Term, SystemF/Type, SystemF/TypeCheck | Missing Data.Star in SystemF/Type at 11.1 |
| SystemF/WtTerm | Missing Category.Functor at 7.8 |
| SystemF/Eval, SystemF/Reduction | Codata.Musical.Notation requires guardedness at 7.1 |
| SystemF/Eval/NoWorkarounds | Same guardedness requirement at 8.1 |

Release `1babe8273` rejected all nine files in reference, cached,
native and projection modes with manifest roots, one job, compact
diagnostics and default limits. For each file stdout and stderr
matched across modes. Keep the import and option checks intact.
