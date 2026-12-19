# Keep a constructor sort open under a successor

The [successor restriction](2840_successor_family.md) can solve an
outer universe to the successor of an open level. Counting this
occurrence as a written level lets the constructor bound choose
zero in `ex25_argument_sort_unsolved`. The owned negative fixture
was incorrectly accepted on `b8845c418`.

Use only unshifted occurrences as evidence for the [written
level](1373_constructor_universe_check_solves_levels.md). Leave
the transport rule intact. Pinned Agda with double checking and
the release checker reject the open sort and accept a later
`P K` that supplies the level. The owned cases 24 and 25 agree
again and the transported family tests still pass. The means
on both controls increased slightly in concurrent runs.

See the [control measurements](../bench/history/2026_12_20_open_sort_successors/README.md).
