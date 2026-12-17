# Comparing explicit function results

These [samples](runs.tsv) compare release OxCaml at 7800c0288 (group23n)
with the [family call change](../../../decisions/2397_explicit_family.md)
(family23b) on a shared Apple M5 Pro. Each row used a fresh process
from Cubical f92da774, in ABBA order.

    /usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda

Both builds returned identical successful output. The table gives the
relative changes in arithmetic means.

| Module | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Truncation.Properties | -0.795% | +0.548% | +0.298% | +0.118% |
| Data.Nat.Properties | 0.000% | +3.571% | -0.177% | -0.090% |

These short controls measure the cost of keeping explicit calls on
already accepted inputs. They cannot establish a general speedup.
