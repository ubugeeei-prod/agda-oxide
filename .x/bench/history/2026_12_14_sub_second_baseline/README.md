# Baseline for sub-second checks

[Decision](../../../decisions/1286_sub_second_checks.md) · [Closure costs](int_closure_costs.tsv)

Release OxCaml 5.4.0+ox binary at `263c1d5d`, arm64 macOS, on
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The machine was shared and its load average stayed between 10 and 30,
so elapsed times are inflated. Retired instructions and peak memory
come from `/usr/bin/time -lp`. Each run is a fresh process that checks
the target and its whole import closure.

| Workload | Kind | Real s | User s | Instructions | Peak memory bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| `Cubical.HITs.SequentialColimit.Properties` | complex | 9.20 | 8.21 | 69,561,659,141 | 487,867,112 |
| `Cubical.Experiments.ZCohomologyOld.KcompPrelims` | complex | 11.64 | 9.68 | 81,132,150,600 | 596,247,320 |
| `Cubical.Data.Int.Properties` (71 KB, largest checked file) | large | 7.80 | 6.68 | 57,026,646,909 | 473,023,208 |
| a root importing all 810 checked modules | many files | 68.63 | 58.62 | budget exhausted | 2,661,171,200 |

`--jobs 8` left `Cubical.Data.Int.Properties` at 7.60 s real and
6.75 s user, against 7.56 s and 6.77 s with `--jobs 1`. One root's
closure is checked sequentially. The 810-module root stopped with
`resource: checking resource budget exhausted`: every module checks
alone, but the closure shares one typing budget.

Agda 2.8.0 took 145.52 s real and 106.51 s user to check the same
`Cubical.Data.Int.Properties` closure from source, and 6.42 s on the
next run with its interface files.

## Where one closure spends its time

The [closure costs](int_closure_costs.tsv) list the instructions to
check each of the 119 modules in that closure together with its own
imports, from the imports parsed out of each source. Every module
below `Cubical.Algebra.Group.MorphismProperties` costs at most 9.05 G
instructions. `Cubical.Algebra.AbGroup.Base` costs 53.07 G, so about
44 G of the 57 G belong to that one module. Checking prefixes of it at
top-level boundaries gave 9.79 G through line 162, 12.49 G through
200, 34.56 G through 260 and 53.11 G through 347. Lines 200–260 call
the `autoUARel` reflection macro. Lines 260–347 define `HomGroup`
with pattern lambdas and `Σ≡Prop`.

`sample` over five seconds of that check attributed 33.3% of samples
to the garbage collector and 14.1% to `caml_hash_exn`, inclusive. The
hashing comes from the identity tables in `quote_shared`, the
variable-bound cache and `quote_part`. Termination checking accounted
for 8.4% and unification for less than 2%.

| Hash in the identity tables | Instructions on `Cubical.Algebra.AbGroup.Base` |
| --- | ---: |
| `Hashtbl.hash` (10 meaningful, 256 total) | 53,053,717,341 · 53,131,273,078 |
| `Hashtbl.hash_param 4 16` | 55,355,981,923 · 55,347,325,208 |
| `Hashtbl.hash_param 10 64` | 53,059,089,668 · 53,059,378,428 |
| `Hashtbl.hash_param 10 32` | 51,461,050,912 · 51,453,891,858 |

A shallower hash collides more often and misses the cache. The
traversal limit alone is worth about 3%. The table lookups compare
identities, so a hash only affects which entries share a bucket.
