# Dependent mixed fields

The [field check](../../../decisions/1047_mixed_fields.md) takes
HITs.Truncation.Properties on upstream f92da774 past truncOfProdIso.
The next failure is in decode-fun. Keep the [496 complete checks](../2026_12_13_indexed_projection/README.md)
unchanged.

For 23 small examples, all four evaluation modes matched Agda 2.8.0
with double checking on six acceptances and 17 rejections. These
cover prefix and postfix calls, sibling fields, hidden recursive
arguments, wrong endpoints and circular definitions. One cycle was
rejected at an endpoint before the termination check. Agda reported
both problems.

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 654771ca. Both builds produced identical output for
HITs.FiniteMultiset.Properties and HITs.S2.Base. Across
[eight pairs](pairs.csv) median wall time moved from 855 to 850 ms,
user time stayed at 810 ms and peak RSS rose from 130,031,616 to
130,138,112 bytes. Retired instructions increased by 0.45% from
7,435,403,067 to 7,469,195,203.
