# Sort comparison and pruning modules

Compared `d7c5fcc78` with the sort and pruning extraction on arm64 macOS
using the pinned OxCaml compiler and native test flags. The full test
executable reported identical names and results for all 252 cases.
The reference suite retired 3.527–3.533 billion instructions in ABBA
order. The candidate used 3.530–3.531 billion. Both used 0.20–0.21
seconds of user CPU time.

The allocation probe reused 101 registered path, narrowing, metavariable,
level order, sort, projection, and inference cases. Sixty-four cases
matched in both pairs and 37 allocated less. Summed across one execution
of each sampled case, the reduction was 29,040 bytes. The largest
change was 152,936 to 136,840 bytes in the shifted-variable level
comparison. The path and addition-inversion cases sampled here were
unchanged.

Early versions supplied partially applied functions to the level atom
scans. Direct recursive scans with fully applied comparison callbacks
preserved the original term and fuel checks while avoiding those
closures.

[Per-case samples](allocation.csv) · [Full suite samples](suite.csv) · [Decision](../../../decisions/1766_unify_sorts_and_pruning.md)
