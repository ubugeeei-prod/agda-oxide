# Infer projections preceding a fixed constructor

An earlier reference run stopped at an implicit argument
in the proof of Empty. The new retry can reconstruct earlier fields
of the erasure configuration without projecting the fixed strictness
field. A trial that ran this inference eagerly specialized an outer
argument to the strict branch and rejected the projected application
in the new head order test. Delaying the choice preserves both prefix
and postfix forms. The [local signature controls](examples.tsv) agree
with Agda 2.8.0 double checking on 48 positive and 11 negative examples
in the four evaluation modes. These include generalized and explicit
indices, local helpers, incorrect result indices and remaining holes.
The adjacent tests also cover projection order, an escaping argument
and an incompatible endpoint. Lint and 2,360 named native cases passed.

The [reference controls](controls.tsv) compare release builds on `0c1008975` before
(base203) and after (gc205n) in ABBA order. Use 256 copies of the
local helper test with the index of V explicit on both signatures.
Both check 531 definitions. Mean user time stayed at 0.030 s and peak
RSS changed from 27,508,736 to 27,426,816 bytes. Append the incorrect
dependent field. Both reject it at the same location. Mean user time
rose from 0.030 to 0.040 s, near timer resolution, while peak RSS
changed from 27,574,272 to 27,475,968 bytes. Mean retired instructions
increased by less than 0.3% on either control. No package path is
counted by these controls.
