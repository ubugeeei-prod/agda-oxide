# Constructors with inferred field types

These release checks use the same [25 roots, arguments and order](../2026_12_17_mutual_aliases/README.md).
A is 468453091. B includes [mutual aliases](../../../decisions/2398_mutual_aliases.md)
and [constructor checks](../../../decisions/2400_mutual_fields.md).
C also includes the [with grammar fix](../../../decisions/2399_with_applications.md).
All eight outputs matched byte for byte.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 1.31 | 1.16 | 86818816 | 9737805255 |
| B | 1.48 | 1.23 | 86327296 | 9664285819 |
| B | 1.23 | 1.13 | 87244800 | 9689443692 |
| A | 1.20 | 1.07 | 87834624 | 9650727726 |
| A | 0.86 | 0.81 | 85311488 | 9675972722 |
| C | 0.85 | 0.80 | 85016576 | 9680128936 |
| C | 0.86 | 0.81 | 85835776 | 9650542398 |
| A | 0.95 | 0.86 | 86605824 | 9658940862 |

Mean user time rose from 1.115 to 1.18 s for B and fell from 0.835 to
0.805 s for C against its paired baseline. Mean instruction counts
changed by less than 0.2% in either comparison. The shared host's load
changed between batches. These controls do not establish a speedup.
