# What limits coverage and speed

Release build of `0a3736fde` on two 32-vCPU testboxes (AMD EPYC),
2026-12-23.

## Coverage

Every module without a recorded success, checked from source with the
manifest include roots, `--jobs 1` and the default budgets, 28 at a time.
Files that Agda 2.8.0 rejects are left out. [Each result](remaining.tsv).

| Set | Left | Timeout | Budget exhausted | Diagnostic |
| --- | ---: | ---: | ---: | ---: |
| 47 additional projects | 189 | 64 | 13 | 112 |
| Cubical `f92da774` | 191 | 174 | 12 | 5 |
| agda-categories | 12 | 0 | 12 | 0 |
| **All** | **392** | **238** | **37** | **117** |

So 275 of 392 (70.15%) stop on the cost of checking. The timeout was 80 s for
the additional projects, 60 s for Cubical and 100 s for agda-categories, on
loaded machines, so a longer run can move a file from the second column to
another. The table does not show whether the 275 would pass with more time.
Of the 189, Agda accepts 125, and its result for the other 64 is undetermined.

The 12 files of agda-categories stop at four places:
`Complete.Properties.SolutionSet` (6 files), `Monoidal.PointwiseTensor`,
`Kleisli.CounitalCopy` and `End.Parameterized` (2 files each).

The 112 diagnostics in the additional projects:

| Cause | Files |
| --- | ---: |
| `abstract_binding_trees`, where Agda's result is undetermined | 24 |
| Cohesion and crisp variables (`--cohesion`, `@♭`) in agda-unimath | 23 |
| One [square endpoint](../../../decisions/0705_square_endpoint_oracle.md) in Cubical v0.9 | 18 |
| Reflection in `standard_library_meta` | 17 |
| Goals left unsolved | 13 |
| `--type-in-type` | 8 |
| Other | 9 |

## Time

[CPU samples](profile.txt) over 283 corpus files, stratified by project, 26 at
a time under a 60-second timeout.

| Work | Share of all CPU time |
| --- | ---: |
| Evaluator (`Eval.*`) | 39% |
| Garbage collection | 23% |

Both are sums over the 70 hottest symbols, so they are lower bounds. The
runtime's frame table, built at startup, is 0.1% of all time but 12.6% of the
average file, because most files finish quickly. The same report lists the
slowest files.

## Growth

Generated modules that still grow faster than their size:

| Workload | Sizes | CPU s |
| --- | --- | --- |
| Shared subterms that expand to a tree | 16, 18, 20 | 0.17, 0.67, 3.07 |
| Layers of modules that import all of the layer before | 10, 20, 40 | 0.01, 0.08, 1.26 |
| Clauses that match on two constructors | 20, 40, 80 | 0.02, 0.09, 1.17 |
| Chain of public re-exports | 250, 500, 1000 | 0.06, 0.22, 0.99 |

## Agda 2.8.0

Median CPU seconds of three fresh processes after a warmup, from source. The
five modules ran side by side, first under Agda and then under Ag2O.
[All samples](agda.csv).

| Module | Ag2O | Agda | Ag2O MB | Agda MB |
| --- | ---: | ---: | ---: | ---: |
| `Data.Nat.Properties` | 0.28 | 22.98 | 105 | 947 |
| `Data.Fin.Properties` | 0.35 | 30.07 | 119 | 1,007 |
| `Data.Nat.DivMod` | 0.39 | 31.82 | 124 | 988 |
| `Data.List.Properties` | 0.49 | 39.03 | 142 | 998 |
| `Categories.Morphism` | 0.12 | 9.58 | 59 | 370 |

The commands are those of the
[earlier comparison](../2026_12_15_fresh_sources/README.md#reproduction), with
the Nix build of Agda 2.8.0. Agda ran with `--ignore-interfaces`; reusing
interfaces makes it much faster.
