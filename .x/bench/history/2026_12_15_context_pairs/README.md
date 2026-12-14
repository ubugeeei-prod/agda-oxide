# Inferring paired contexts

[Decision 1416](../../../decisions/1416_context_pairs.md) · [New files](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory now passes **148 of 472** modules. The three new
paths increase the [previous 3,241](../2026_12_15_joined_sections/current.txt)
to **3,244 of 9,424** (34.42%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
These files do not depend on Cubical. Totals for a single revision
are 3,191 with v0.9, 3,194 with 2d159b4d and 3,242 with f92da774.

## Replay

At 961e153d `Definition/Typed/Size.agda` failed at 40:28.
With the projection change the three paths in list order checked
1,073 definitions per evaluator in one process. Use the [same command
and library roots](../2026_12_15_qualified_sections/README.md#replay).
The reference, cached, native and projection runs produced identical
stdout with empty stderr. Agda 2.8.0 checked imports of all three.
The four evaluators also checked 180 definitions in `context.agda`
and Agda accepted it with `--no-libraries --double-check`.

## Common work

Check the unchanged import `Definition/Typed.agda` in a fresh process
with a single job under `/usr/bin/time -lp` on Apple silicon with
pinned OxCaml. Use before, after, after, before order. Output matched
byte for byte for 713 definitions.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| 961e153d | 5.18, 5.72 | 46.170, 46.213 | 631767040, 631685120 |
| With projection change | 5.90, 5.73 | 46.230, 46.310 | 631717888, 633257984 |

Average user time rose 6.7% during concurrent builds and checks.
Average instruction count rose 0.17% and peak RSS rose 0.24%.
These two pairs do not isolate the cost of the additional match.
