# Sharing subtree bounds within one transport

Compare the checker at `08117919` with the [line bounds change](../../../decisions/1387_line_bounds.md)
on the same sources. Use the pinned OxCaml 5.4.0+ox release build, Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`, one fresh Darwin arm64
process per row and one checker worker. The unrelated backend and EvalJIT
changes on main were excluded. Use the same absolute paths in both runs.
All figures below are single runs on a shared machine.

## Stop at the same point

For a diagnostic build only, apply [checkpoint.patch](checkpoint.patch)
to both trees before building. With `AT_META=112191`, stop before allocating
the next meta in `Cubical/HITs/SmashProduct/Pentagon.agda`. Both builds
reached origin 5880 with 107,395 solutions, 112,191 metas, 8,074 globals
and no postponed equations. The forced stop reported resource exhaustion
and status 3. The earlier 175M budget was insufficient for the control.

| Metric | Before | After | Change |
| --- | ---: | ---: | ---: |
| Charged steps | 235,323,312 | 63,617,193 | −73.0% |
| Retired instructions | 289,535,235,212 | 198,903,349,734 | −31.3% |
| Allocated bytes at marker | 21,132,701,608 | 21,114,858,112 | −0.08% |
| Maximum RSS in bytes | 2,231,517,184 | 2,203,975,680 | −1.2% |

The counters align a prefix. They do not establish equality of every
solution or predict the cost of checking the complete file.

```sh
AT_META=112191 /usr/bin/time -lp ag2o check --jobs 1 --eval-mode native \
  --max-steps 650000000 --diagnostics compact --include "$ROOT" \
  "$ROOT/Cubical/HITs/SmashProduct/Pentagon.agda"
```

## Check the original budget

Repeat without the patch at 100M steps. Successful checks have byte-identical
stdout. The three resource diagnostics have the same status and message.
An equal budget on an incomplete check can reach different work.

| Module | Status | Instructions in billions, before → after | Max RSS in MB, before → after |
| --- | --- | ---: | ---: |
| HITs.SmashProduct.Hexagon | 33 definitions | 115.418 → 115.109 | 1,212 → 1,215 |
| Displayed.Subst | 26 definitions | 4.091 → 4.094 | 87 → 86 |
| Relation.Binary.Order.Woset | 0 definitions | 7.253 → 7.224 | 160 → 160 |
| HITs.SmashProduct.Pentagon | exhausted | 211.906 → 229.604 | 1,872 → 2,577 |
| Algebra.Group.GroupPath | exhausted | 126.199 → 126.037 | 444 → 456 |
| Relation.Binary.Order.Woset.Simulation | exhausted | 206.596 → 206.128 | 836 → 1,107 |

In particular, the candidate continues beyond the common marker on
Pentagon. Its higher peak at 100M steps matters when using a fixed
budget. The RSS changes on the two other unfinished checks also warrant
further measurement.

## Choosing a scope

At the original 100M cutoff, 74,141,734 steps in Pentagon came from
the bound walk. Of those, 67,896,133 were in 1,205 completed traversals
longer than 10,000 visits while opening or closing a line. A threshold
exit when a rigid exceeded the fresh point and skipping small cache
insertions separately left the checker at origin 5844 with 112,190
metas. Sharing only in the projection or only in the primitive also
stopped there. Borrowing a fresh table for both moved past this point.
Replacing a disabled outer table too saved just 261k extra steps at the
checkpoint and increased whole-process instructions on the Woset
Simulation and GroupPath budget runs. Keep the narrower scope.
