# Check Various.index in TypeTopology

Various.index imports fourteen modules, including Various.Types2019.
The earlier result for that dependency did not exercise the other
imports together. Check this root separately with all four evaluators
and the default budgets. Each reports zero local definitions, as
expected for an import index.

Count only this file. Does the top-level index fit the same limits
when it also pulls in the other parts of the library?

See the [replay and cumulative inventory](../bench/history/2026_12_23_type_topology_various_index/README.md).
