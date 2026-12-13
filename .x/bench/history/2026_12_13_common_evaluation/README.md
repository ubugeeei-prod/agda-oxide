# Shared evaluation during checking

The [shared evaluator](../../../decisions/1021_common_evaluation.md)
runs the same fixed Cubical rules in all four modes. Compare a26ea0a7
(base) with its evaluator changes from 9fc13493 (common) in isolation,
before the final defensive recheck for a capture nested inside an
opening scope. Keep reference mode, the default, for both builds.
All family and native counters were zero.

## Completed modules

Use the pinned Cubical v0.9 and standard library v2.4 on macOS arm64,
OxCaml 5.4.0+ox, release profile, one worker and a fresh process per
root. The [paired measurements](common.csv) alternate root and binary
order, discard one warmup and report separate medians of five rounds.
Wall time includes process startup. Bytes are cumulative OCaml allocation.
Each check must exit successfully, print the expected filename and exact
definition count and have the expected counter format.

| Module | Wall seconds | Steps before | Steps after | Bytes change |
| --- | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 2.0097 → 0.3458 | 10,288,972 | 1,541,407 | −83.68% |
| Foundations.Cubes.Subtypes | 0.4827 → 0.1731 | 6,055,439 | 1,068,978 | −78.91% |
| Categories.Constructions.Slice.Base | 0.7629 → 0.3938 | 12,972,084 | 2,151,244 | −46.43% |
| Categories.Isomorphism | 0.2146 → 0.1745 | 2,642,794 | 1,012,794 | −17.92% |
| Foundations.HLevels | 0.1282 → 0.1236 | 568,504 | 453,253 | −7.27% |
| Data.Nat.Properties | 0.2142 → 0.2154 | 444,623 | 444,061 | −0.37% |
| Data.Bool.Solver | 0.2690 → 0.2695 | 661,370 | 660,490 | −0.73% |

The two standard library controls were slightly slower. In a preliminary
isolation, restricting the transport bound to live captures alone with
direct field dispatch left Cubes above ten million steps. Sharing across
faces and opening records in an evaluation scope made the larger
difference there. The individual reductions interact.

[All 171 previously accepted Cubical roots](initial.csv) checked in both
builds. The inventory includes repeated imports. Steps fell from
117,030,365 to 56,284,270 (−51.91%) and cumulative bytes from
55,365,941,464 to 41,583,625,968 (−24.89%). Both fell on 170 roots.
Experiments.CohomologyGroups spent zero steps and allocated 96 extra
bytes. Other builds were active during this inventory. Use its counters
only. These observations compare acceptance and summaries. An independent
test of the new evaluator must also cover failures and resource limits.

## Reproduce

Apply [the measurement patch](measure.patch) in a disposable checkout
of each source. For common, apply the production diff of 9fc13493 on top
of a26ea0a7. The final nested capture guard is safe to keep for replay.
Build the CLI and retain both binaries. The driver accepts a comma-separated
mode list and root list. Zero rounds visits every selected module once.

```sh
dune build --profile release agda-oxide/bin/agx.exe
ocaml -I +unix unix.cma measure.ml 5 reference slice,cubes,sub,iso,levels,nat,bool ./base.exe ./common.exe
ocaml -I +unix unix.cma measure.ml 0 reference inventory ./base.exe ./common.exe
```

The measurement-only stop in rename.ml targets the separate upstream
Woset run. It was never reached on these successful checks.
