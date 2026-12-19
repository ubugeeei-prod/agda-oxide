# Restricted reduction of macro goals

[Two ABBA rounds](controls.tsv) used fresh release processes for
Cubical Mini `Meta/Record.agda` on the prepared [source tree](../2026_12_19_cubical_mini_discreteness/README.md).
Each checked 222 definitions with one worker in reference mode under
the default budgets. A used the code at `bcb02193a`. B adds the
restricted goal changes in this revision. Mean user CPU was 2.200
and 2.183 seconds respectively. Peak RSS was 162,447,360 and
161,939,456 bytes. These runs measure an existing client for regressions.

Separately, [308 prior paths](replay.tsv) passed in all four modes
at `bcb02193a`, using one job and at most 32 targets per process.
The [unit path](../2026_12_19_cubical_mini_unit_paths/README.md) was
checked separately at the same revision. No new inventory entries.
