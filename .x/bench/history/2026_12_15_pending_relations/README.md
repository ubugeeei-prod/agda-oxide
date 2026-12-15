# Higher directed graphs in agda-unimath

[Decision 1455](../../../decisions/1455_pending_relations.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,346](../2026_12_15_configuration_families/current.txt)
plus 3 newly verified paths bring the total to **3,349 of 9,424** (35.54%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,296 for v0.9, 3,299 for 2d159b4d and 3,347 for f92da774.

agda-unimath reaches **1,926 of 3,071**. Before e9ea4aa5 a local
relation could not be applied at higher-directed-graphs.lagda.md:42:63.
The four evaluators checked higher-directed-graphs (6 definitions),
large-higher-directed-graphs (10), then the graph-theory index (0 local
definitions) in one invocation with identical stdout and empty stderr.
The index checks its imports. Agda 2.8.0 accepted all three original
sources using --no-default-libraries --double-check in a clean library.

```sh
f=.x/fixtures/git/agda_unimath/src
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact --include "$f" \
  "$f/graph-theory/higher-directed-graphs.lagda.md" \
  "$f/graph-theory/large-higher-directed-graphs.lagda.md" "$f/graph-theory.lagda.md"
```

## Control

Reference mode on graph-theory/directed-graphs.lagda.md yielded
identical output for 24 definitions. Compared with 17f8e0c6 the candidate
also includes the recursive Cubical path change. With pinned OxCaml and
/usr/bin/time -lp, mean elapsed time was unchanged while user time rose
1.21% and retired instructions rose 0.013% under concurrent load.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 17f8e0c6 | 1.51 | 1.39 | 146227200 | 8774185299 |
| e9ea4aa5 | 1.32 | 1.25 | 145342464 | 8775282703 |
| e9ea4aa5 | 1.30 | 1.26 | 145997824 | 8757568788 |
| 17f8e0c6 | 1.11 | 1.09 | 145833984 | 8756335834 |
