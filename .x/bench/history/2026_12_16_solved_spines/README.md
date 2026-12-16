# Force an exposed solution once

Compare linepair (3b2e016177e404124f1b013d6d92a1fedd3e4cea)
and oncechecked (195eb031cbd80bbb9349e3fe5d52a956619300c1 with
[2264](../../../decisions/2264_solved_spines.md) applied).
The intervening change adds tests only. Repeat the
[lossy line protocol](../2026_12_16_lossy_line_bounds/README.md) on
the shared Apple M5 Pro. All four processes for each input agree
on status and stdout. Each percentage compares arithmetic means of
two runs per build in [ABBA order](runs.tsv).

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| GroupPath | −4.84% | −5.51% | −5.17% | +0.32% |
| gp158 | +0.04% | −0.68% | −0.52% | +6.21% |
| Sigma | +0.16% | +0.55% | −1.38% | +3.02% |
| OrderedPair | −0.02% | −0.23% | +1.56% | +4.74% |
| Sum | −0.94% | −3.17% | +3.52% | +11.07% |

All measured wall means rose during concurrent browser, compiler and
checker runs. Even the two baseline GroupPath times varied from 38.10
to 44.10 seconds. The work and memory reduction on the full module is
repeatable across both pairs. There is no general latency claim.

The complete GroupPath checks 127 definitions at 290 million steps
in each run and at 220 million in a separate candidate run. It still
exhausts the default budget. The reduced identity call in the new
test originally spent eight steps on lossy fallback. It now spends
five in all four modes.
