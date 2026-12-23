# Check the group-theory index in agda-unimath

The group-theory index depends on both the
Grothendieck group construction
and [abelianization](3760_unimath_abelianization.md).
Check the complete graph as a separate root. The release candidate
checked the index with no local definitions in reference, cached,
native and projection modes using the default budgets.

Agda 2.8.0 independently accepted the index in the pinned export
after removing its own interface and keeping dependency interfaces.
With `+RTS -M4G -RTS` the run took 41.93 seconds, used 33.03 seconds
of user CPU and reached 1,703,739,392 bytes peak RSS.

Among the remaining 187 roots in the 47 additional projects,
the [supplementary upstream results](3757_graded_timeout_results.md)
bring the accepted count to 158, leaving 29 undetermined.
The finite-group-theory index still needs independent checks.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_group_theory_index/README.md).
