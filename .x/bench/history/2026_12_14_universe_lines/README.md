# Closing universe lines in smash products

[Decision 1380](../../../decisions/1380_universe_lines.md) changes line
closure in universe composition. On an Apple M2 Max with the workspace
OxCaml compiler, compare the executable at `03e0f623` with this change.
Use the unmodified Cubical checkout at `f92da774` with its library flags.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference \
  --diagnostics compact --include "$ROOT" "$ROOT/Cubical/HITs/SmashProduct/Base.agda"
```

| Build | Definitions | Retired instructions | User seconds | Max RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| Before | 197 | 89,322,133,854 | 8.85 | 685,326,336 |
| After | 197 | 88,576,030,974 | 8.77 | 671,825,920 |

The two outputs matched byte for byte. Each row is one run alongside
other checks. Timing is illustrative.

For `Hexagon.agda`, the earlier run was stopped externally for memory
growth. There is no equal-work speed ratio for that file. After the
change, the reference evaluator checked all 33 definitions in 22.60 s
wall time. Native evaluation took 22.51 s wall time, retired
231,057,523,759 instructions and used 1,818,263,552 bytes maximum RSS.
Agda 2.8.0 accepted the original file with the library flags.

## Package coverage

At [b6c5009c](https://github.com/ubugeeei-prod/agda-oxide/commit/b6c5009c)
the [addition](additions.txt) to the [previous 811 files](../2026_12_14_iterative_sets_sum/checked.txt)
brings the cumulative [inventory](checked.txt) to **812 of 1,257** files
(64.60%) in [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
Reference, cached, native and projection evaluation printed identical
results. The 75-second probe of `Pentagon.agda` was inconclusive and
contributes no file to the count.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" \
  "$ROOT/Cubical/HITs/SmashProduct/Hexagon.agda"
```

## Combined replay at aa9be853

The 812 paths were rechecked with the implementation at `b6c5009c`.
The same 127 direct and grouped checks as in the
[previous replay](../2026_12_14_iterative_sets_sum/README.md) covered
807 distinct inputs. Two more invocations checked CategorySolver's
Solver and Reflection, then KcompPrelims and IterativeSets.Sum.
The separate Hexagon run completed the inventory. Deduplication
left exactly the paths in [checked.txt](checked.txt).

Agda 2.8.0 also accepted Pentagon. The Git blob IDs for both inputs
match the pinned upstream checkout. From that checkout, run

```sh
agda --no-libraries --safe --cubical --no-import-sorts \
  -WnoUnsupportedIndexedMatch --guardedness -i . Cubical/HITs/SmashProduct/Hexagon.agda
agda --no-libraries --safe --cubical --no-import-sorts \
  -WnoUnsupportedIndexedMatch --guardedness -i . Cubical/HITs/SmashProduct/Pentagon.agda
```
