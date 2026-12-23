# Separate checker limits from external stops in TypeTopology

The [earlier survey](../bench/history/2026_12_23_bottlenecks/README.md)
used a wall timeout. Replay nine of the remaining roots without that
timeout. Use the release build of `40f290f6a` with the core changes
from [the wide call trial](3783_wide_pattern_calls.md) in `17cefacfb`.
The fixture is `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.
Run each file in a fresh process with the default checker limits.

```sh
dir=.x/fixtures/git/type_topology/source
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact --include "$dir" \
  "$dir/$file"
```

A separate observer stopped a process with SIGTERM when a sample of
resident memory exceeded the guard. Peak RSS can exceed that sample.
The durations of stopped processes cover only the work before the
signal. Other checks ran concurrently.

| File | Guard KiB | Stop | Wall s | User s | Peak RSS bytes |
| --- | ---: | --- | ---: | ---: | ---: |
| `DedekindReals/Extension.lagda` | 5,450,000 | guard | 177.83 | 56.72 | 5,762,088,960 |
| `DomainTheory/Continuous-and-algebraic-domains.lagda` | 5,450,000 | guard | 192.31 | 81.44 | 5,638,422,528 |
| `Groups/MoreGroupsArticle.lagda` | 5,450,000 | guard | 273.49 | 130.74 | 5,629,952,000 |
| `Locales/LawsonLocale/PointsOfPatch.lagda` | 5,450,000 | budget at 137:42 | 59.64 | 53.58 | 3,613,687,808 |
| `UF/Classifiers-Old.lagda` | 5,450,000 | guard | 101.11 | 52.71 | 5,781,045,248 |
| `DomainTheory/Examples/Ordinals.lagda` | 5,100,000 | guard | 103.98 | 63.13 | 5,391,712,256 |
| `DomainTheory/Part-II.lagda` | 5,100,000 | guard | 133.56 | 64.20 | 5,310,644,224 |
| `Locales/Spectrality/LatticeOfCompactOpens-Duality.lagda` | 5,100,000 | budget at 422:13 | 61.31 | 12.32 | 239,632,384 |
| `MetricSpaces/DedekindReals.lagda` | 5,100,000 | guard | 137.13 | 53.12 | 5,280,038,912 |

The two checker diagnostics reproduce the survey locations. Both
processes exited 3. The seven external stops give no checker verdict.
Keep all nine paths out of coverage.

Investigate the duality proof first. It stopped at the local opening
of `Ideal 𝒥` with under 240 MB resident. Which operations spend the
budget when that second copy is opened?
