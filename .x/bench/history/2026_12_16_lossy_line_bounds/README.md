# Reuse variable bounds inside one lossy transport

Compare pathcall (db149b8218829d88437a88902f96046ecd9dd1ee) with
linebound (same tree plus the evaluator change in
[2262](../../../decisions/2262_lossy_line_bounds.md)).
Use the [path parameters protocol](../2026_12_16_path_parameters/README.md)
on the shared M5 Pro, with the pinned release build, one job, Cubical
f92da774 and a fresh process per input. Only the unmodified GroupPath
file uses an extended budget, 290 million steps for both builds.

[Process samples](runs.tsv) follow ABBA order. All four runs for each
input returned zero with byte-identical output. The table compares
arithmetic means of two runs per build.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| GroupPath | −5.55% | +3.67% | −2.09% | −3.84% |
| gp158 | −3.37% | −1.58% | −3.69% | −4.22% |
| Sigma | +0.04% | −0.02% | +0.90% | −0.70% |
| OrderedPair | −0.07% | +0.07% | −0.50% | −2.41% |
| Sum | +0.01% | +0.20% | +0.87% | +0.73% |

The full file checks 127 definitions, including in a separate run
at 235 million steps. The extra peak memory on that file is about
40 MiB. The shorter prefix benefits in both instructions and peak
memory. Timing differences on the small inputs overlap with variation
between runs. GroupPath still exceeds the default 100 million steps
and does not count toward coverage.
