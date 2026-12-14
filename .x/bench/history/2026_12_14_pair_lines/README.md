# Transporting dependent second projections

[Decision 1381](../../../decisions/1381_pair_lines.md) extends the
[universe line measurement](../2026_12_14_universe_lines/README.md).
On an Apple M2 Max with the pinned OxCaml compiler, compare `fb19ce3d`
with the extended line builder on Cubical `f92da774`. Use one fresh
process per row and mode. Other checks ran concurrently. All eight
runs returned byte-identical output with 33 definitions.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode "$MODE" \
  --diagnostics compact --include "$ROOT" "$ROOT/Cubical/HITs/SmashProduct/Hexagon.agda"
```

| Mode | Wall seconds before → after | Retired instructions in billions | Max RSS in decimal GB |
| --- | ---: | ---: | ---: |
| Reference | 22.60 → 12.21 | unavailable → 122.50 | 1.816 → 1.232 |
| Cached | 22.57 → 12.11 | 230.99 → 122.62 | 1.815 → 1.245 |
| Native | 22.51 → 12.21 | 231.06 → 122.61 | 1.818 → 1.243 |
| Projection | 22.91 → 12.18 | 233.19 → 123.29 | 2.250 → 0.993 |

The first reference measurement timed the external deadline wrapper,
so its retired instruction count is omitted.

For `Pentagon.agda`, the earlier reference run was stopped after
69.67 seconds at 11.25 GB RSS. The new run reported resource exhaustion
after 20.80 seconds at 2.08 GB RSS. These are different stopping points.
The file stays outside the coverage inventory.
