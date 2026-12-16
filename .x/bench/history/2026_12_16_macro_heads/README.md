# Inline inspection of linked macro goals

Compare f77218b94 (`pathbase`) with [2282](../../../decisions/2282_macro_heads.md)
(`pathauto`) using OxCaml 5.4.0+ox release builds on an M5 Pro. Use
the fresh processes and [checkout](../2026_12_16_stuck_spines/README.md)
from the stuck spine checks. The [ABBA runs](runs.tsv) have identical
stdout within each group in reference mode with default limits. Values
compare means of two samples per build. The machine ran concurrent checks.

| Label | Cubical input | Instructions | Peak RSS | User CPU | Wall |
| --- | --- | ---: | ---: | ---: | ---: |
| auto | Displayed/Auto | −0.18% | −0.02% | +0.81% | −2.70% |
| base | Algebra/CommRing/Base | −0.01% | −0.33% | −2.74% | −4.45% |
| full | Algebra/Group/GroupPath | −0.04% | −0.02% | −1.96% | −2.72% |

Agda 2.8.0 accepted Algebra/CommRing/Univalence. The original checker
refused inline constructor translation at 43:10. The new build exhausted
the default budget. All [four diagnostic runs](extended.tsv) completed
with 149 definitions using `--max-steps 140000000`. These runs are
excluded from the default coverage count.
