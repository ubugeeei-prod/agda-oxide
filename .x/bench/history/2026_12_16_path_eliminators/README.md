# Keep retained path calls under their eliminator

Compare main (73b17dc54ef4630d70db65de43e83527c7d16a72) with retain
(the same tree plus [2281](../../../decisions/2281_path_eliminators.md)).
Release builds ran on the dedicated 32-vCPU Linux Testbox with Cubical
f92da774, one job and a fresh process per input. Every input exited
zero. The four outputs of each input are byte-identical. The Linux
kernel there has no `perf`, so [the samples](runs.tsv) record wall
time, user CPU and peak RSS in ABBA order.

| Input | Module steps | User CPU | Peak RSS |
| --- | ---: | ---: | ---: |
| GroupPath | −38.21% | −32.87% | −41.26% |
| gpHom | −69.58% | −60.88% | −70.24% |
| Sigma | +0.00% | −2.15% | +0.10% |
| OrderedPair | +0.00% | −2.27% | −0.10% |
| Sum | +0.00% | +2.17% | +0.00% |
| Univalence | 0.00% | +12.50% | +0.33% |
| MorphismProperties | 0.00% | +0.86% | 0.00% |

User CPU and peak RSS compare means of two runs per build. A second
pair of builds added one line printing the steps each root module spent.
[Their counts](steps.tsv) are deterministic. GroupPath fell from
90,196,348 to 55,734,348 steps. The three IterativeSets controls spent
4 to 68 more steps. Univalence takes 0.04 to 0.05 s, so its
percentage reflects timer resolution.

All 823 modules listed in the [composed record fields record](../2026_12_16_composed_record_fields/checked.txt)
check with both builds, with identical sorted output, using 32 jobs on
the Testbox. Both builds took about 4 minutes 20 seconds.

gpHom is the isolation from the [inspection depth record](../2026_12_16_inspection_depth/README.md):
lines 1–54, 139–150, 159–170 and 207–226 of GroupPath. Agda 2.8.0
accepts it and reports 94 ms for `pre-PathPGroupHom` with
`--profile=definitions`.

Steps per GroupPath declaration group, from the same step builds:

| Line | Definition | Main | Retain |
| ---: | --- | ---: | ---: |
| 153 | `uaCompGroupEquiv` | 10,605,962 | 10,610,927 |
| 202 | `coh-coh` | 24,687,154 | 15,489,286 |
| 220 | `pre-PathPGroupHom` | 28,418,578 | 7,664,157 |
| 240 | `PathPGroupHomₗ` | 3,883,236 | 1,586,694 |
| 258 | `PathPGroupHomᵣ` | 3,814,679 | 1,574,702 |

## Where the steps went

A step-weighted stack sampler and per-equation counters were built only
for diagnosis. On the earlier main 22cab74b9, `pre-PathPGroupHom` spent
46 million steps. Nine type checks of solved metavariables cost 590,699
steps each. Each one applied a solution containing
`ΣPathP … (isoToEquiv-fst … idGroupEquiv) i` at `i0`. Two retained calls
of `isoToEquiv-fst` used 261,000 steps each. Path application
had already reduced `uaGroup idGroupEquiv i` through its body.
The solution therefore no longer had the endpoints of the eliminator.
The same lost endpoints dominated the boundary checks of the path lambda
`λ s → transport …` and the checks of the `GroupEquivJ>` motives.
