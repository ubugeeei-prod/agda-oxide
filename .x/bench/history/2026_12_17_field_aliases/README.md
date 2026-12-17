# Quoting field aliases

Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
in reference mode with one job on Darwin arm64. A is the release
checker from 6feea7a20 and B includes the [alias change](../../../decisions/2414_quoted_field_aliases.md).
All four outputs matched for 23 definitions.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.38 | 3.23 | 338477056 | 38949811731 |
| B | 3.24 | 3.17 | 338018304 | 38919810441 |
| B | 3.25 | 3.18 | 337952768 | 38918216250 |
| A | 3.23 | 3.16 | 337936384 | 38916100043 |

User time and peak RSS on B were within the ranges observed on A.
Retired instructions varied by less than 0.09% over the four samples.
