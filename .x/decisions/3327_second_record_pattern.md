# Wait for the second record pattern's domain

When checking a lambda such as `λ a (mk x) → x`, the second
domain can still be a metavariable. The constructor of a record
without eta does not resolve it. A later operand may determine
the record, as in Equality's Erased.Level-1.

Use the same wait condition for initial checking and replay.
Keep the projected carrier case in cubical mode. A forced replay
still checks the pattern, the record's pattern directive and
the body. Neither a missing scrutinee type nor the wrong constructor
passes. The change moves the pinned module past line 342. Its
erased lambda at line 530 still fails.

See the [control measurements](../bench/history/2026_12_21_second_record_pattern/README.md).
