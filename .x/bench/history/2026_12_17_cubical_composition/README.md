# Composed path goals

[Runs](runs.tsv) compare release builds on 81c0d53ea before (base18u)
and after (ord18v) [the planner change](../../../decisions/2368_composed_transports.md).
Each row is a fresh process running `ag2o check --jobs 1 --include .
--diagnostics compact Cubical/<root>.agda` from Cubical f92da774 with
the pinned OxCaml. The two builds alternated in ABBA order on a shared
Mac. All statuses and stdout matched. From the two-run means:

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | +5.52% | +0.40% | −0.11% | +0.23% |
| Tactics.CommRingSolver | +9.53% | +1.12% | +0.08% | −0.03% |

Concurrent builds and checks overlapped the timings. Both wall means
rose. The Torus control ranged from 4.14 to 6.18 seconds before the
change. These small samples do not establish a stable timing effect.
