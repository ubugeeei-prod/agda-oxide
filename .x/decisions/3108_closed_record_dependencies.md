# 3108. Check the dependencies of closed record solutions

A local signature can duplicate a large record proof at every use
of its parameter. Reuse the written domain only for an ordered rigid
prefix with the same binder, body and checked call. For a solution
starting with two lambda fields, inspect the syntax and captures
before expanding the record. Require a stable completed prefix.
Keep the dependency walk local, charge the checking budget and use
ordinary readback for unknown entries, cycles and exhausted scans.

Tests include a frozen entry assigned to a later hole and a deferred
field with an unresolved argument. Which other record shapes account
for repeated settlement in Parameterized? See the
[measurements](../bench/history/2026_12_21_closed_record_dependencies/README.md).

## Test discovery

Both full verification jobs on ec7830036 stopped before running the
specifications because the two new regression cases lived in the parent
metas test file. Register the same cases from metas_dependencies_test.ml.
The workspace inventory now finds tests for 439 of 439 implementations.
Lint and the unchanged 167 metas cases plus one level differential passed.
