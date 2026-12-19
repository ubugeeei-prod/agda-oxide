# Written endpoints in reduced path goals

The [endpoint check](../../../decisions/2733_reduced_path_endpoints.md) exercises a macro that matches both PathP
and a definition inside its first endpoint. No package counts change.

[Alternating one-job reference checks](controls.tsv) agreed on 61
definitions for Logic.Omniscience. A at b5c31bfea averaged 3.7925 seconds
user CPU with peak RSS 173,096,960 bytes. B with this change averaged
3.7725 seconds with peak RSS 173,080,576 bytes. Other work ran concurrently.
