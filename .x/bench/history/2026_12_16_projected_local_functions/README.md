# Projected functions in lifting algebra proofs

TypeTopology at `db9692d2733ffa5dca6256b6ad35e61cc53ccce3` supplied
two modules under `source/Lifting`.

| Module | SHA-256 |
| --- | --- |
| A, AnAlgebraWhichIsNotAlwaysFree.lagda | `577b2a9073a6f59e2e7422870ce067569d96188be843d6eae353b9944d0612fc` |
| B, AnAlgebraWhichIsNotAlwaysFree-blackboard.lagda | `92717a2d74f75dd9b4bf1780b31e3e3002cc0e30b14ee217fd304d77baa7e1a0` |

Agda 2.8.0 accepted both in a scratch package. Build
`agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox on the
shared Apple M2 Max. Use the original source directory as `ROOT`.
Each check includes imports and starts a fresh process.

```sh
agda --no-default-libraries "source/Lifting/$f" +RTS -M4000M -RTS
/usr/bin/time -lp timeout 6s "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Lifting/$f"
```

Originally A failed at 202:53 and B at 896:18. Postponing the entire
lambda exceeded the memory budget and was abandoned. Expanding at
the lambda alone still failed at 318:76 in A when applying a local
map. The change integrated as 14dac533 checked A (189 definitions)
and B (493 definitions) with byte-identical output across modes for
each module.

| Module | Mode | Wall s | User s | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| A | Reference | 2.02 | 1.98 | 303792128 |
| A | Cached | 2.03 | 1.98 | 303169536 |
| A | Native | 2.02 | 1.98 | 303759360 |
| A | Projection | 2.04 | 2.00 | 297304064 |
| B | Reference | 3.06 | 2.99 | 504102912 |
| B | Cached | 3.03 | 2.97 | 505430016 |
| B | Native | 3.04 | 2.95 | 504184832 |
| B | Projection | 3.02 | 2.92 | 501481472 |

For equal work, compare against the trial on cc687bb3 calling
`Metas.settle e` at a projected flexible lambda binder in deferred
non-Cubical local checking outside shadowing, retrying the lambda
only if the meta was solved. Use module A in reference mode in
trial, targeted, targeted, trial order. Move `timeout 6s` ahead of
`/usr/bin/time -lp` to count instructions of the executable itself.
All four outputs were identical.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| Trial | 2.02, 2.01 | 303284224, 304021504 | 20517179049, 20492167625 |
| Targeted | 2.00, 2.02 | 303677440, 304152576 | 20488790125, 20487635949 |

Peak RSS rose by 131072 bytes. Mean instructions differed by less
than 0.1%. These runs do not establish a speedup.

Three valid and eight invalid controls agreed with Agda 2.8.0
`--no-libraries --double-check` across all modes. Invalid domains,
applications, results and unresolved helpers remain rejected.
One extra valid control without eta still fails in Ag2O. The lint
target, 117 expression, 110 metavariable and 136 elaboration tests
and two differentials passed. Agda double-checked `metas.agda`
and Ag2O checked 58 definitions in reference mode.
