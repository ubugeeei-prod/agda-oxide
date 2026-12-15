# Qualified instances in modality examples

[Decision 1456](../../../decisions/1456_qualified_instances.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,349](../2026_12_15_pending_relations/current.txt)
plus 2 newly verified paths bring the total to **3,351 of 9,424** (35.56%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,298 for v0.9, 3,301 for 2d159b4d and 3,349 for f92da774.

Graded Type Theory reaches **235 of 472**. Agda 2.8.0 accepted both
imports using the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
At d2accc08 (integrated as e1367a2b) each file produced identical
output in all four modes. Run separately.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

| File under Graded/Modality | Definitions |
| --- | ---: |
| Morphism/Configuration/Examples.agda | 7,638 |
| Extended/K-not-allowed/Some-erased-matches.agda | 395 |

## Resources

On b5c643b4 Examples exhausted the default step budget after 40.93
user seconds at 3,116,367,872 bytes peak RSS. With the same limit
the candidate finished in reference, cached, native and projection
modes in 41.39, 44.67, 40.27 and 44.84 user seconds respectively.
Peak RSS was 3,792,076,800, 3,824,664,576, 3,855,908,864 and
3,796,533,248 bytes. The incomplete run is excluded from speed comparisons.

Graded/Usage.agda in reference mode checked 1,053 definitions identically.
Pinned OxCaml, /usr/bin/time -lp. Mean retired instructions fell 0.25%.
Mean user time increased 4.56% during concurrent checking.

| Build | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| b5c643b4 | 2.39 | 404471808 | 17690457249 |
| d2accc08 | 2.51 | 405405696 | 17635770862 |
| d2accc08 | 2.53 | 403193856 | 17618139588 |
| b5c643b4 | 2.43 | 403881984 | 17652777844 |

## Isolated work bound

[The scope workload](crowded.agda) declares 16 qualified indexed instances,
96 ordinary names and 17 uses of an implicit instance argument.
Agda 2.8.0 accepted it with --no-libraries --double-check. Set
`--max-steps "$N"` on the reference command above without the package
includes. The minimum successful limit fell from 40,914 on b5c643b4
to 4,466 on d2accc08 (−89.1%). The integrated e1367a2b build reproduced
the second boundary. At each successful boundary Ag2O checked 134
definitions. One step below each boundary it reported resource
exhaustion. This measures work on the isolated example.

## Combined replay

[Individual reference runs](replay.tsv) on e1367a2b covered the 25 paths
added since 6c245808. Each ran in its own process with --jobs 1, default
limits and compact diagnostics. Up to three processes ran concurrently.
All 25 exited successfully without diagnostics and matched the previously
observed counts (16,316 definitions total). The graph-theory index
contributes zero local definitions and checks its imports.

Use the include roots from the corresponding library checks for
[agda-unimath](../2026_12_15_pending_relations/README.md),
[agda-categories](../2026_12_15_projection_captures/README.md),
[Cubical](../2026_12_15_recursive_path_images/README.md)
and Graded Type Theory above. Cubical paths are relative to the
f92da774 export. Apple Silicon CLI SHA-256
`9a278b260acf8081c04f96a2287d8742e470065c9a2d405a50ccdd819d09a832`.
The same checkout passed the full uncached check with 10,208 native
tests and 259 Agda files.
