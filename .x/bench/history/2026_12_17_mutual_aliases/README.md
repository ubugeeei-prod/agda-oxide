# Inferred mutual aliases

Compare release builds of 468453091 (A) and the
[mutual header change](../../../decisions/2398_mutual_aliases.md) (B)
on a shared Mac during a concurrent build. Each process checks the
[thirteen Cedille roots](../2026_12_17_cedille_ial/additions.txt) followed
by the [twelve IAL roots](../2026_12_17_ial_termination/additions.txt) with
`check --jobs 1 --diagnostics compact --no-libraries` and includes for
IAL then Cedille src. All four outputs matched byte for byte.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 1.24 | 1.06 | 85852160 | 9699698594 |
| B | 1.83 | 0.91 | 84377600 | 9695507768 |
| B | 1.34 | 1.12 | 87457792 | 9749940885 |
| A | 1.04 | 0.94 | 85950464 | 9669701021 |

Mean wall time increased from 1.14 to 1.585 seconds. Mean user time
increased by 1.5% and retired instructions by 0.39%. These short
controls cannot separate the wall time change from contention.
