# 2896. Replay all previously complete packages

Count a package as complete only if every inventory path checks. For
the 16 complete packages in the [pinned inventory](../bench/history/2026_12_20_cubical_mini_pair_sections/projects.tsv),
the same release binary checked all 1,937 paths. The other 36 have
outstanding paths. Keep the cumulative path inventory separate from
this replay. No new path is claimed by a rerun.

The combined standard_library_classes and mech_type_theories invocations
ran out of source bytes after 30 and 44 paths respectively. Discard those
partial runs and account for all 98 and 227 paths independently, using
the default limits for every invocation. Which remaining shared import
can bring another full package through both the checker and Agda? See the
[measurements](../bench/history/2026_12_20_completed_packages/README.md).
