# Supply the record to copied instance projections

The declaration `open R ⦃...⦄` changes the visibility of the record
argument in each copied projection. In `r .field` the operand already
supplies that argument. Read its visibility at the recorded position
in the copy's closed telescope, including the surrounding module's
parameters. Charge each traversed binder and send the operand through
ordinary argument checking. A function-valued field must not silently
select another record and accept the written operand as a function
argument. The same check rejects an earlier instance parameter of the
wrong type, as pinned Agda does.

Agda 2.8.0 with safe double checking and the patched checker agree on
a parameterized field, an in-scope competing record, a missing instance,
the selected value, a changed value, a trailing function argument and
the wrong principal type. All 33 records, 85 instances, 89 expression
and 59 heads cases passed, including two new regression cases. The
record eta, erasure and irrelevance differential suites also passed.

See the [control](../bench/history/2026_12_13_cardinality/diagram.md) and the
remaining limitation for separately generated absurd lambdas.
