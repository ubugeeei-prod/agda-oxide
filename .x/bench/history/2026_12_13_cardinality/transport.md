# Finite cardinality and transport through functions

The installed baseline (install446) is e957ff7b. The retained variant is v4. Run each check with --jobs 1 --diagnostics
compact and --include pointing at Cubical f92da774. Use the default
evaluator and limits. The two input files in official97 matched the git
blobs at f92da774. Record /usr/bin/time -lp per process. Other package
checks ran concurrently.

## Selection

A separate observation build printed call stacks as the remaining
step budget crossed multiples of 1,048,576. Fifty-two samples had
Cubical.Data.Fin.LehmerCode.example as the last installed global.
Fifty-one of these included quote_part. The ensuing type computes the
example at a concrete argument. The original check ran out of steps
during Cardinality.fiberCount.

In [pairs.csv](pairs.csv), v1 enables quote_line for abstract_line and for all open
levels, domains and codomains of transport_function. v2 only enables
the record-line scope for closed signature evaluation. v3 only changes
abstract_line. Both v2 and v3 ran out of steps. v1 and v4 both reached
an unresolved implicit argument at Cardinality.agda line 626 column 46.
Do not count this as a checked module or compare timings across
different diagnostics. Retain v4, which changes only the domain and
codomain. Each read owns a bounded table keyed by physical identity
and binder level. Capture and rewriting retain ordinary readback.

## Equal output

The last four LehmerCode rows of pairs.csv are two alternating pairs.
Both builds checked 68 definitions. Times are medians in seconds and
peak resident sizes are in bytes.

| Build | Wall | User | Peak RSS | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| install446 | 37.365 | 36.30 | 2,285,076,480 | 360,181,601,388.5 |
| v4 | 32.825 | 31.26 | 2,273,198,080 | 300,335,392,466.5 |

[small.csv](small.csv) runs HITs.FiniteMultiset.Properties and HITs.S2.Base in the
same process for each row. All eight rows returned 52 and 4 definitions.
The eval and unify tests passed 115 and 202 named cases respectively.
The new test checks ordinary and captured reads of a shared graph under
one and two binders in all four evaluators.
