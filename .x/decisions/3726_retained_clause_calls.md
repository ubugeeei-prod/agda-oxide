# Inspect retained proofs before quoting a solved application

A retained application may close over a proof larger than both
short syntax scans. On SharpElementsCoincideWithSpectralPoints,
after retaining projected indices and solved family calls, full
quotation in inspect_clause exceeded a 2 GiB external guard.
Collecting calls during shared readback instead still ran out of
steps. A diagnostic build using the charged instance scan completed
the 964 definitions with a peak footprint of 355,893,920 bytes.

Before full quotation, try the existing instance traversal with a
single allowance shared across the clause. Its raw scan rules out
only earlier references. The readback visitor records group members
and a flexible head or exhausted allowance still requires quotation.
Revisiting a member does not duplicate it. No global budget changes.

The termination suite passed, including a captured proof with a
discarded member argument and a call after that proof in all four
modes. The two differential cases passed. The release controls
isolate this change on 5e2c8d02f plus the projected let change from
b4b488436, before integrating the termination refactoring. The new
scan alone does not establish a package result.

See the [control measurements](../bench/history/2026_12_23_retained_clause_calls/README.md).
