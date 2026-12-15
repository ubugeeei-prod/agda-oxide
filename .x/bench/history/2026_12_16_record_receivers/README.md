# Record receivers in Agda Core and level domains in TypeTopology

[Decision 2110](../../../decisions/2110_reexported_record_receivers.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,560](../2026_12_16_bound_instance_levels/README.md)
plus 9 newly verified paths bring the total to **3,569 of 9,424** (37.87%).

## Agda Core

Agda Core reaches **7/25**. Four roots below already passed at
`12802ee0`. Restoring the record receiver in `28c6538e` enables
Weakening and VarInTerm. The original six modules passed with
Agda 2.8.0 and the four Ag2O modes. Follow the
[private library setup](../2026_12_15_record_parameter_erasure/README.md)
with Agda Core `0c2d2cf3`, Scope `e12c62a9` and agda2hs `abc5e129`.
Use one job, compact diagnostics and default limits per root.
All four modes agreed on every report. Times are elapsed seconds.

| File under src/Agda/Core | Definitions | Reference | Cached | Native | Projection |
| --- | ---: | ---: | ---: | ---: | ---: |
| GlobalScope.agda | 18 | 0.15 | 0.15 | 0.15 | 0.15 |
| Name.agda | 50 | 0.15 | 0.15 | 0.15 | 0.14 |
| Syntax/Context.agda | 12 | 0.15 | 0.15 | 0.15 | 0.16 |
| Syntax/Term.agda | 65 | 0.15 | 0.15 | 0.15 | 0.16 |
| Syntax/Weakening.agda | 43 | 0.16 | 0.16 | 0.16 | 0.16 |
| Syntax/VarInTerm.agda | 26 | 0.16 | 0.16 | 0.16 | 0.16 |

The module suite passed 42 cases and the differential test. Agda
with `--double-check` and all four modes agreed on the five reduced
cases in the decision. Strengthening and Substitute still have
unsolved implicit arguments at 25:63 and 130:41 respectively.

## TypeTopology

The [level domain change](../2026_12_16_shared_level_domains/README.md)
integrated as `8fa55358` checks Dominance.Lifting, Dominance.Initial
and Dominance.index. This brings TypeTopology to **487/1,035**.
Agda 2.8.0 accepted all three original roots with
`--no-default-libraries` at `db9692d2`.

## Equivalent control

Repeat the Agda Core check for Syntax/Term.agda in reference mode
with the pinned development compiler and `/usr/bin/time -lp` on macOS
arm64. A is `8fa55358` and B adds the receiver change.
All eight results matched at 65 definitions. Median user time stayed
at 0.14 s and median elapsed time moved from 0.16 to 0.155 s. Median
instructions changed by less than 0.01% and median peak RSS fell
0.15%. The first A run took 0.82 s. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.82 | 0.14 | 33439744 | 1220533054 |
| B | 0.15 | 0.14 | 33439744 | 1202694664 |
| B | 0.15 | 0.14 | 33341440 | 1202548580 |
| A | 0.15 | 0.14 | 33390592 | 1202947706 |
| B | 0.16 | 0.14 | 33325056 | 1216507998 |
| A | 0.16 | 0.14 | 33357824 | 1202278495 |
| A | 0.16 | 0.14 | 33456128 | 1201982460 |
| B | 0.16 | 0.14 | 33390592 | 1202626851 |
