# A judgement followed by membership

[Decision 1418](../../../decisions/1418_stability.md) · [Addition](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory reaches **156 of 472** files. The new file brings
the [previous 3,251](../2026_12_15_inherited_indices/current.txt)
to **3,252 of 9,424** across 47 projects (34.51%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
The addition uses the standard library. The totals with one Cubical
revision are 3,199 with v0.9, 3,202 with 2d159b4d and 3,250 with f92da774.

## Replay

The checker at e6afb3ba rejects `Definition/Typed/Stability/Primitive.agda`
at 109:37. With the retry change, each [evaluation mode](../2026_12_15_qualified_sections/README.md#replay)
checks its 618 definitions with the same output and empty stderr.
Agda 2.8.0 accepted an import of the unchanged file using the pinned
library flags. The reduced expression and the longer judgement used
alone also agree with Agda under `--double-check`.

## Common work

Check `Definition/Typed/Weakening.agda` in a fresh process with the
reference evaluator, a single job and the same exported source roots.
The 1,301-definition output matched byte for byte. On Apple silicon
with pinned OxCaml, `/usr/bin/time -lp` in before, after, after,
before order gave the following samples during parallel verification.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| e6afb3ba | 6.70, 8.09 | 59.073, 59.211 | 795803648, 797179904 |
| With retry change | 6.54, 7.65 | 59.168, 59.216 | 794804224, 794624000 |

Average instruction count rose 0.08%. Variation between runs
precludes a conclusion about speed.
