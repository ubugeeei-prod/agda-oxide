# Instance search below constructors

[Decision 1419](../../../decisions/1419_constructor_instances.md) · [Addition](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory passes **157 of 472** files. Together with the
[previous 3,252](../2026_12_15_stability/current.txt), the new module
brings the total to **3,253 of 9,424** (34.52%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
The new module uses the standard library. The totals using a single
Cubical version are 3,200 with v0.9, 3,203 with 2d159b4d and 3,251 with f92da774.

## Replay

At 6317e9fc, `Definition/Typed/Substitution/Primitive/Primitive.agda`
stops with an unresolved instance at 2077:8. Agda 2.8.0 checked an
import of the [original source](../2026_12_15_substitution_conversion/README.md#original-sources).
The changed build checks 1,519 definitions with matching output and
empty stderr in all [four modes](../2026_12_15_qualified_sections/README.md#replay).
The next blocker in Quotient.Primitive is an ambiguous constructor at 147:14.

Agda with `--no-libraries --double-check` and each Ag2O mode accepted
three reduced examples and rejected four. With the extra goal
`f {fork x _} {fork (fork x _) leaf}` Ag2O reports unresolved
candidates. We stopped the Agda check after about 90 seconds and
exclude this goal from the comparison.

## Common work

Run `Definition/Typed/Stability/Primitive.agda` in a new process
with the same pinned roots, one job and reference evaluation on
Apple silicon with pinned OxCaml. The two binaries printed identical
results for all 618 definitions. Samples from `/usr/bin/time -lp` in
before, after, after, before order follow.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| 6317e9fc | 6.84, 7.21 | 64.351, 64.449 | 844398592, 844103680 |
| With constructor search | 6.54, 6.65 | 64.307, 64.325 | 844398592, 845496320 |

Mean instructions fell 0.13% and maximum RSS rose 0.13%. Concurrent
workloads make these two pairs insufficient to infer a speedup.
