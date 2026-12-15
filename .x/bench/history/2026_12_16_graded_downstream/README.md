# Six downstream Graded Type Theory modules

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,525](../2026_12_16_lifting_identity/README.md)
plus 6 newly verified paths bring the total to **3,531 of 9,424** (37.47%).

Graded Type Theory reaches **294 of 472**. Each root below passed
with the [branch fix](../2026_12_16_lambda_branches/README.md)
integrated as `ba3a0777`. Use the same command, default limits
and pinned revisions as in that report. The four compact reports
agreed byte for byte for each root. Times are seconds under concurrent
load, with a fresh process per root and mode.

| File under Graded | Definitions | Reference | Cached | Native | Projection |
| --- | ---: | ---: | ---: | ---: | ---: |
| Derived/Sigma/Zero-one.agda | 1001 | 69.89 | 91.42 | 64.14 | 55.22 |
| Has-box-cong/Definable/J.agda | 2947 | 70.12 | 68.08 | 64.90 | 51.08 |
| Modality/Instances/Linear-or-affine/Examples/Bad/No-nr.agda | 1312 | 201.30 | 116.77 | 95.14 | 108.28 |
| Modality/Instances/Linearity/Examples/Bad/No-nr.agda | 1312 | 167.50 | 136.59 | 114.62 | 133.48 |
| Substitution/Properties/Zero-one.agda | 1096 | 81.96 | 50.44 | 49.80 | 55.30 |
| Usage/QuantityTranslation.agda | 7851 | 119.50 | 97.01 | 93.26 | 111.70 |

Agda 2.8.0 checked a driver importing the six byte-identical modules
from a copy of `fbe73619`, with a private library list and
`--no-default-libraries`. The standard library revision was
`2a5a0dec`. The driver also imports
Graded.Modality.Instances.Erasure.Combined.Equivalent, which Ag2O
still rejects at 1664:9 due to an ambiguous constructor. That path
is excluded.
