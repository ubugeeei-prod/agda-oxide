# Avoid expanding solutions whose reads are already counted

A solved argument to a lifted helper can unfold an entire ordinal
structure. The polarity walk needs only the parameter uses it adds.
For a closed lambda solution applied to the whole clause context
in order, use a bounded syntactic upper bound on reads. Skip expansion
only if every read maps to bits already present. Fall back on unknown
reads, permutations, captures, rewriting and under binders. Inspect
the final argument first in the one-level helper analysis so explicit
uses can cover preceding implicit arguments.

The regression checks a chain of 128 dependent domains. The original
release test exceeded the 100-step allowance for the covered case.
All four modes now meet it, and a new use or a permuted application
still marks the second slot. The pinned ordinal cumulative hierarchy
addendum passed the previous analysis of the small quotient order.
It still exhausts the default budget during index telescope refresh
and stays outside the ledger.

See the [control measurements](../bench/history/2026_12_22_covered_solution_reads/README.md).
