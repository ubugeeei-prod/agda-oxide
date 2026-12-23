# Current timings, limits and specification costs

Release build of `265d8ddd1` on two 32-vCPU testboxes (AMD EPYC),
2026-12-23. This repeats the [measurements of `0a3736fde`](../2026_12_23_bottlenecks/README.md)
after the changes of the day and times every specification of this repository
under both checkers.

## Coverage

The 392 modules of the previous report, checked again from source with the
same roots, budgets and timeouts, 28 at a time. 19 of them have a recorded
success ([additional projects](../2026_12_23_categories_presheaf_completeness/current.txt),
[agda-categories](../2026_12_23_categories_presheaf_completeness/categories.txt),
[Cubical](../2026_12_23_cubical_abbreviated_types/checked.txt)) and are not
counted as left. On these loaded machines 18 of the 19 reached the timeout.
[Each result](remaining.tsv).

| Set | Left | Timeout | Budget exhausted | Diagnostic |
| --- | ---: | ---: | ---: | ---: |
| 47 additional projects | 180 | 65 | 3 | 112 |
| Cubical `f92da774` | 187 | 183 | 1 | 3 |
| agda-categories | 6 | 6 | 0 | 0 |
| **All** | **373** | **254** | **4** | **115** |

So 258 of 373 (69.17%) stop on the cost of checking. The table does not show
whether they would pass with more time. No module moved from a failure to a
first recorded success. `group-theory.abelianization-groups` in agda-unimath
exhausted its budget in the previous report and now passes in 12 s; the
coverage total already counted it.

## Specifications

All 744 `.agda` files under `agda-oxide/` and `lib/`, without `lib/agda` and
the editor examples. Each file is checked from source in a copy of its
directory with `lib/proof_prelude`, four processes at a time. Agda 2.8.0 ran
three times with `--safe --without-K`, Ag2O five times with
`--safe --jobs 1`. Both accept all 744, Ag2O under each of its four
evaluators. [All samples](specifications.csv).

| Sum of per-file median CPU s | Files | Agda 2.8.0 | Ag2O | Ratio |
| --- | ---: | ---: | ---: | ---: |
| All | 744 | 120.11 | 8.05 | 14.9 |
| `lib/natural` and `lib/nat128` | 7 | 9.66 | 2.66 | 3.6 |
| All others | 737 | 110.45 | 5.39 | 20.5 |
| Files of the [2026-12-16 report](../2026_12_16_self_hosted_specifications/README.md) | 328 | 93.59 | 5.75 | 16.3 |

Ag2O is faster on every file. The median ratio is 9.4: many of the files are
small, and Ag2O then spends most of its few milliseconds on starting.

On the 328 files of the earlier report Ag2O took 5.82 s on
[2026-12-17](../2026_12_17_natural_specifications/README.md) and 5.75 s now.
`lib/natural/natural.agda` fell from 2.08 to 1.51 s. The other large
specifications took 12 to 19% longer than in that run. Alternating 15 single
runs of both builds on one idle machine confirms part of it:

| Specification | `e86ff4bec` | `265d8ddd1` | |
| --- | ---: | ---: | ---: |
| `natural_digits` | 0.226 s | 0.253 s | +12% |
| `natural_arithmetic` | 0.235 s | 0.255 s | +9% |
| `natural_words` | 0.271 s | 0.283 s | +4% |
| `syntax/lex/lex` | 0.050 s | 0.049 s | −3% |

So three of the natural-number specifications became slower between the two
builds. The cause is open.

`natural` is still the most expensive file, with 19% of the total. A symbolic
power in it unfolds into a large term.

## Time

[CPU samples](profile.txt) over 314 corpus files, stratified by project, 26 at
a time under a 60-second timeout. The previous sample had 283 files.

| Work | Share of all CPU time |
| --- | ---: |
| Evaluator (`Eval.*`) | 42% |
| Garbage collection | 23% |

Both are sums over the 70 hottest symbols, so they are lower bounds.

## Growth

| Workload | Sizes | CPU s |
| --- | --- | --- |
| Shared subterms that expand to a tree | 16, 18, 20 | 0.00, 0.00, 0.00 |
| Pairs of Fibonacci shape under an equality | 20, 24, 28 | 0.00, 0.05, 0.38 |
| Layers of modules that import all of the layer before | 20, 40, 80 | 0.01, 0.08, 0.61 |
| Clauses that match on two constructors | 40, 80, 160 | 0.01, 0.05, 0.32 |
| Chain of public re-exports | 250, 500, 1000 | 0.00, 0.01, 0.06 |

Medians of three runs. The Fibonacci shape is the one that still grows
exponentially. The previous report had 3.07 s for the shared subterms at 20,
1.26 s for the layers at 40, 1.17 s for the clauses at 80 and 0.99 s for the
chain at 1,000.

## Agda 2.8.0

Median CPU seconds of three fresh processes after a warmup, from source, with
the [previous method](../2026_12_23_bottlenecks/README.md#agda-280).
[All samples](agda.csv).

| Module | Ag2O | Agda | Ag2O MB | Agda MB |
| --- | ---: | ---: | ---: | ---: |
| `Data.Nat.Properties` | 0.27 | 21.82 | 104 | 976 |
| `Data.Fin.Properties` | 0.34 | 28.61 | 119 | 981 |
| `Data.Nat.DivMod` | 0.37 | 31.11 | 124 | 985 |
| `Data.List.Properties` | 0.47 | 36.81 | 141 | 987 |
| `Categories.Morphism` | 0.12 | 9.32 | 60 | 361 |

Agda ran with `--ignore-interfaces`; reusing interfaces makes it much faster.
Both checkers were 2 to 6% faster than in the previous run, so these values
are not evidence of a faster Ag2O on these modules.
