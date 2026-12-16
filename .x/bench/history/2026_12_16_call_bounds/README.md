# Key live bounds by the result of a call

Compare push26 (0092209a13feb0d0a90c7391c8da649d29d024e7) with
boundkey (its docs-only successor 3e5ba5e8b plus
[2268](../../../decisions/2268_call_bounds.md)).
Follow the [nested call protocol](../2026_12_16_nested_calls/README.md)
with a 150 million step limit on GroupPath. All other inputs keep the
default limit. All four outputs per input match byte for byte and exit
zero. The table compares arithmetic means of two fresh processes per
build on the shared M5 Pro in [ABBA order](runs.tsv).

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| GroupPath | −3.26% | +3.25% | −1.71% | −3.11% |
| gp158 | −1.02% | −0.16% | −2.81% | −2.29% |
| Sigma | −0.11% | +0.31% | −0.45% | −1.74% |
| OrderedPair | +0.06% | +0.17% | −0.50% | −5.49% |
| Sum | −0.03% | +0.34% | +2.21% | +0.76% |

GroupPath peak RSS rose in both pairs. Its instruction count fell
from about 174 billion to 168 billion. Concurrent compiler and
checker runs limit interpretation of the small timing differences.
