# Named hidden arguments in reflection and twelve further checks

The [previous 2,810 files](../2026_12_14_library_reflection_tci/current.txt)
and [15 additions](additions.tsv) bring the [inventory](current.txt)
to at least 2,825 of 9,424 files (29.98%) across 47 projects.

| Project | Before | After |
| --- | ---: | ---: |
| TypeTopology | 422 | 428 |
| agda-unimath | 1,796 | 1,800 |
| Graded Type Theory | 71 | 73 |
| standard-library-meta | 38 | 41 |

The first 358 [probes](probes.tsv) targeted uncounted roots and
their importers in 39 projects at e55ef9fa. Twelve passed, 343 failed
and three reached the 22-second deadline. These checks included
`DiscreteGraphicMonoids.Free`, the relative monad index and categories
of group actions. The remaining 37 probes cover every uncounted
standard-library-meta source with [the named argument fix](../2026_12_14_named_continuation/README.md).
`Reflection.Utils.TCI`, `Reflection.Utils.TCM` and `Tactic.AnyOf` passed.
The other 34 failed. The log flattens and abbreviates diagnostics.

Check each path separately with `ag2o check --jobs 1 --diagnostics compact`
and one `--include` per [manifest](../../../fixtures/manifest.json) root
in order before the path. The survey used at most two processes per
batch and the deadlines in the log. Replay the 15 successful files
one at a time at 85d7e317 with the same flags and default checking
limits. Every path and definition count matched. The replay binary's
SHA-256 was `4b54909a711820f380ad0db4d2144a299b829bdab56f917bef963887eb0ce3a2`.
