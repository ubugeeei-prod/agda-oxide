# Share qualified name traversal within an instance search

In a diagnostic run of Configuration/Examples, 280 of 500 samples taken
every 200,000 checker steps fell in instance visibility. A memo for the
top scope alone did little because that scope changes between searches.
Avoid cross-search invalidation by collecting the first visible prefix
for each candidate ID during a single traversal. Start it only when a
direct name misses and there are multiple candidates. Discard the table
after collection. Keep the single-candidate path and candidate order.

Scope identity includes openings, aliases, section parameters and the
current treatment of erased names. The tests exercise a hidden candidate
made visible through a later rename and a section variable that must not
survive its scope. The isolated instance suite passed 93 cases.

The traversal still charges work and depth. The usual step limit applies
to the [fixture and control](../bench/history/2026_12_15_qualified_instances/README.md).
Example checking now completes, but peak RSS rose. Further optimization
should measure the additional work allowed by a successful run separately
from the cost of the search.
