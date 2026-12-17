# Numeral scheduling controls

Compare release OxCaml at 661f64de8 (faces23d) with the
[grouped application change](../../../decisions/2396_grouped_numerals.md)
on 6d23c427d (group23n). Each [row](runs.tsv) is a fresh process
on a shared Apple M5 Pro at Cubical f92da774.

    /usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda

The ABBA samples had equal successful output. Changes in arithmetic means follow.

| Module | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Truncation.Properties | +4.28% | +3.02% | -0.24% | +0.04% |
| Data.Nat.Properties | +6.35% | 0.00% | -0.14% | -0.15% |

Both wall times grew in this short run. The instruction counts moved
in opposite directions. These samples cannot establish a general speedup.
