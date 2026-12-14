# Navigation index recording

[Recorder](../../../../agda-oxide/semantics/elab/resolutions.ml) · [Index](../../../../agda-oxide/semantics/navigation/navigation.ml) · [Decision](../../../decisions/1293_checker_navigation_index.md)

Hover and go to definition read what the checker resolved. A check that is
asked for the index records each resolved occurrence; the first hover or
definition request prints the recorded symbols into the plain index. The
two costs were measured separately on two of the repository's own safe Agda
models, checked from source with their builtin imports.

A scratch driver called `Check.run` once per process, without `~navigate`
(plain), with `~navigate` but without asking for the index (recorded), and
asking for the index (indexed). Release OxCaml 5.4.0+ox on arm64 macOS under
shared load, three alternating runs each, `/usr/bin/time -lp`. All variants
printed the same declaration count and remaining step count:
`unify.agda` 1,071 declarations and 99,916,271 steps left, `clauses.agda`
591 and 99,931,193. The indexed runs held 14,797 and 9,349 occurrences.
Allocation is `minor + major − promoted` words from `Gc.quick_stat`.

| Input | Variant | Instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| `core/unify.agda` | plain | 498,153,711 · 498,910,937 · 510,543,985 | 101,990,608 | 26,034,176 – 26,132,480 |
| | recorded | 560,555,878 · 562,096,873 · 563,226,453 | 104,103,552 | 28,508,160 – 28,753,920 |
| | indexed | 655,157,588 · 657,571,229 · 658,151,560 | 123,690,368 | 31,653,888 – 32,309,248 |
| `elab/clauses.agda` | plain | 442,534,615 · 442,739,569 · 442,775,135 | 100,027,872 | 24,035,328 – 24,133,632 |
| | recorded | 485,196,689 · 486,038,713 · 486,762,124 | 101,813,712 | 25,624,576 – 25,640,960 |
| | indexed | 547,503,425 · 548,634,282 · 549,225,731 | 114,143,736 | 27,344,896 – 27,508,736 |

Recording costs 12.6% and 9.7% more instructions per check, with 2.1% and
1.8% more allocation. Most of it is collector work for the retained
variable types. Printing the index on the first request adds 18.9% and 14.3%
of a plain check. Whole processes include startup and the builtin imports.

The first implementation printed every symbol at the end of each check and
kept each variable's whole context. It cost 52% more instructions on
`unify.agda`. Three changes brought it here: a variable keeps only its type,
context depth, and binder names; binder sites come from one pass over the
tokens instead of a backward search per use; and printing waits for the
first request, keeping the session until then. Uses of one binder in one
context share their printed type.

Printing signatures from their read-back type values, so that solved
metavariables show (46c5bddb), raised the indexed runs to 664,727,499 and
665,410,630 instructions on `unify.agda` and 550,141,321 and 552,493,812 on
`clauses.agda`, against 561,003,790–561,390,183 and 485,946,403–489,469,166
recorded. The first request now costs 20.9% and 14.5% of a plain check.

A check without `~navigate` records nothing: only an option test runs at
each recording point.
