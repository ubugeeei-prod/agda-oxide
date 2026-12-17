# With-functions under NON_TERMINATING

The [eight Cedille roots](../2026_12_17_cedille_aliases/additions.txt)
include ordinary with clauses. Each row ran the whole list in a fresh
release process with one job, compact diagnostics, no libraries and
explicit includes for Cedille src and IAL. A is the checker at 2a2b9b5a4
and B adds the [seal inheritance](../../../decisions/2401_sealed_with.md).
The outputs were byte-identical. The newly accepted rename.agda
checked 26 definitions in each of the four modes.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.99 | 0.57 | 69648384 | 3684475031 |
| B | 6.67 | 0.57 | 69861376 | 3689080045 |
| B | 2.42 | 0.58 | 70107136 | 3688468051 |
| A | 2.08 | 0.58 | 70221824 | 3687993275 |
| A | 2.51 | 0.58 | 69222400 | 3687723894 |
| B | 1.98 | 0.65 | 69763072 | 3671811122 |
| B | 1.66 | 0.65 | 69025792 | 3681072248 |
| A | 1.52 | 0.60 | 69304320 | 3680379897 |

The first batch ran during concurrent package checks and the second
during verification. Mean user time rose from 0.5825 to 0.6125 s.
Mean retired instructions changed by less than 0.1%. Wall times were
highly variable, including a 6.67 s run on B.
