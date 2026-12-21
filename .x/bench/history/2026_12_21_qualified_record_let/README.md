# Check qualified record constructors in let patterns

The [ABBA controls](lets.tsv) add this change to the
[earlier projection build](../2026_12_21_earlier_second_projection/README.md).
The positive checked 1,113 definitions with 0.01 s mean
user time and peak RSS of 26,411,008 to 26,443,776 bytes.
The negative rejected the same equality at 902:7, taking
0.015 to 0.010 s with peak RSS of 26,345,472 to 26,394,624
bytes. [PerfectMaps](controls.tsv) checked 399 definitions
at 1.515 s mean user time in both builds. Peak RSS changed
from 149,700,608 to 149,651,456 bytes.

Agda 2.8.0 with double checking and the checker agreed on
seven successes and fourteen rejections. The cases include
data constructors, where clauses and named hidden fields.
Definition.Typed.Decidable.Internal reached the blocked
projection at line 4725 after the qualified let at line 3398.
The combined build passed lint and 2,561 native cases.
