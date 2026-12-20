# Bound expansion of already evaluated arguments

Use release builds on pinned Agda Unimath, reference mode, one job.
For each foundation module, A is 7c454b47b and B applies the
[rename change](../../../decisions/2930_retained_expansion.md) alone.
Alternate ABBA once or twice. All runs retained the same definition
counts. Timings are mean user seconds and RSS is the maximum in bytes.

| Input | Definitions | A CPU | B CPU | A RSS | B RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| [set-quotients](set_quotients.tsv) | 60 | 45.54 | 21.33 | 887,062,528 | 487,112,704 |
| [set-truncations](set_truncations.tsv) | 72 | 2.633 | 2.458 | 251,478,016 | 228,622,336 |
| [equivalences](equivalences.tsv) | 78 | 0.965 | 0.980 | 146,178,048 | 146,669,568 |

Set quotients used 53% less user CPU and 45% less peak memory.
Equivalences regressed by 1.6% in user CPU, with 0.25% more retired
instructions. The combined build on fd7cbd16f also checked
foundation/functoriality-set-quotients (47 definitions) in 23.63 user
seconds at 494,567,424 bytes RSS. The [previous reference run](../2026_12_21_quotient_functoriality/integration.tsv)
took 42.20 user seconds at 889,503,744 bytes. This last comparison
includes intervening changes. No new file is counted for this run.
