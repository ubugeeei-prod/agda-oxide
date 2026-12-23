# Check properties of complete categories

The previous [survey](../bench/history/2026_12_23_bottlenecks/remaining.tsv)
exhausted the checker budget in SolutionSet. Rechecking that dependency
alone would not establish the larger import. Check the full root
separately with each evaluator.

The earlier 2,400,000 KiB external memory guard stopped a preliminary
reference run. A rerun with more memory on the experimental wide-call
build checked 1,069 definitions. Use the narrower implementation for
the count. Neither the original fixture nor the internal checker limits
changed.

SolutionSet was already counted. Add only the explicit root and leave
its importers for independent checks.

See the [replay and cumulative inventory](../bench/history/2026_12_23_categories_complete_properties/README.md).
