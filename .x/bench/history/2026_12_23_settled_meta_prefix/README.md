# Settled meta prefix and indexed call graphs

Release builds of `89b2b0846` (A) and the
[change](../../../decisions/3715_settled_meta_prefix.md) (B) on a 32-vCPU
Blacksmith testbox (AMD EPYC). Hardware counters are not available there.

## Corpus

Callgrind instruction counts for 76 corpus files, drawn at random from those
that finish within three seconds, with `789f87146` against `a06633334`.

| | Before M | After M | Change |
| --- | ---: | ---: | ---: |
| Total | 254,991 | 252,711 | −0.89% |

The median file changed by −0.1%, the best by −6.9% and the worst by +0.03%.
Slower files were not counted.

**Correction.** This record first reported 7.2% less CPU time and 11 more
accepted files over 303 files. That comparison always ran the old build first.
The same script reports 4.1% less CPU time and four more accepted files when
both sides are one binary, so those figures are withdrawn. With the order
balanced, one binary still differs from itself by up to 4%, so the CPU time
of a loaded machine cannot resolve this change. Exit status and output agreed
on every file that finished under both builds.

## Scaling

Generated modules with one recursive function per name, checked in one
process each.

| Calls | A s | B s |
| --- | ---: | ---: |
| Ring of 100 functions | 5.94 | 0.13 |
| 40 functions that all call each other | 0.21 | 0.02 |
