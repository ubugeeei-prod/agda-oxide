# Local definitions in a reflected proof operand

[Retaining module parameters](../../../decisions/2719_captured_clause_parameters.md) preserves 17 definitions in
Meta.Marker. [Alternating reference runs](controls.tsv) with one worker
at `a109ecb10` and with this change averaged 2.1525 and 2.1025 seconds
of user CPU, peaking at 156,172,288 and 156,123,136 bytes RSS.
Concurrent checks affected the first run. Quotation (32), head
instances (1), head operands (10), head application (5), instances
(153), elaboration (151), expression (162), metaprograms (135),
definitions (61) and both differential tests passed. No path is added.
