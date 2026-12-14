# Extensive setoids and combined package checks

The [agda-categories inventory](categories.txt) now contains
**459 of 502 files (91.43%)**. It combines the
[original 457 paths](../2026_12_13_ag2o_replay/categories.txt),
[the indexed multicategory](../2026_12_14_singleton_laws/README.md)
and `Categories.Category.Instance.Properties.Setoids.Extensive`.
The pinned sources have an [upstream Agda 2.8.0 check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check).

The [earlier survey](../2026_12_13_category_indices/agda_categories.json)
reported a mismatch at 52:56. The file already passed at `03e0f623`.
At [47e3b616](https://github.com/ubugeeei-prod/agda-oxide/commit/47e3b616)
each evaluator checked all 377 definitions with default limits.

```sh
c=.x/fixtures/git/agda_categories/src
s=.x/fixtures/git/standard_library/src
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$c" --include "$s" "$c/Categories/Category/Instance/Properties/Setoids/Extensive.agda"
```

| Mode | Wall seconds | Max RSS in bytes |
| --- | ---: | ---: |
| reference | 20.16 | 3,512,057,856 |
| cached | 20.04 | 3,512,369,152 |
| native | 20.09 | 3,513,565,184 |
| projection | 20.72 | 3,572,580,352 |

The count is cumulative. Posets and monoidal Rels still failed type
checking. The 2-Functor check reached the resource limit.

## Other package checks at the same revision

The [812-file Cubical replay](../2026_12_14_universe_lines/README.md#combined-replay-at-aa9be853)
passed again with 807 distinct files in the grouped checks, the four
remaining previous inputs checked together and Hexagon checked separately.
The [standard library](../2026_12_13_two_sphere/README.md#whole-list-replays-at-41063155)
passed all 1,187 inputs in two batches of 1,024 and 163 with two jobs.
Both streams, including 25 warnings, matched the `03e0f623` run byte for
byte. The three [new agda-unimath files](../2026_12_14_map_domains/additions.txt)
and the indexed multicategory also passed individually.
