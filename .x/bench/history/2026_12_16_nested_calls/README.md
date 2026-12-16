# Reuse completed calls inside a lossy reduction

Compare oncechecked (510c558e2d7860baeb4c0ae6f4717906163f6797)
and calls1 (the same tree with the implementation from
[2267](../../../decisions/2267_nested_calls.md)). Follow the
[lossy line protocol](../2026_12_16_lossy_line_bounds/README.md)
using the release profile on the shared Apple M5 Pro, Cubical f92da774,
one job and a fresh process per input. GroupPath alone uses 290 million
steps in both builds. All runs exited zero. The four outputs for each
input are byte-identical.

Compare arithmetic means of two runs per build in [ABBA order](runs.tsv).

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| GroupPath | −27.32% | +6.52% | −29.21% | −34.06% |
| gp158 | −15.97% | −21.48% | −18.20% | −28.66% |
| Sigma | −0.47% | −2.70% | −1.79% | −0.66% |
| OrderedPair | −0.28% | −0.61% | +0.49% | +0.98% |
| Sum | +0.54% | +0.96% | +1.77% | +2.46% |

On GroupPath, keeping intermediate values alive raised peak RSS from
1.13 to 1.21 GB. Instructions fell from 239 to 174 billion in both
pairs. The baseline wall times varied from 34.93 to 43.49 seconds
under concurrent load. Sum was slightly slower on all four measures.

Separately, the candidate checked all 127 definitions at 190 million
steps and exhausted the budget at 125 million. The first 206 lines,
with the module renamed to gp206, check 121 definitions under the
default limit. The full module remains outside the coverage count.
