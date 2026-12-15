# Separate record field declarations and eta tests

Keep constructor and projection elaboration in Records. Give the private
Records_fields module the last field position and the checks on declarations
that precede it. Re-export before_field to preserve the original inferred
interface. The longest implementation now has 640 lines.

The first extraction increased allocation by eight bytes per generated
record. Track the current and last field positions as separate arguments
to a tail call. The pinned compiler verifies the zero-allocation contract.
The [measurements](../bench/history/2026_12_15_records_modules/README.md)
include the initial increase and the variation in CPU time.

Leave records.agda unchanged for proof controls. The new specification
models the former pair fold and proves the same boundary for both walks
by induction on declarations. It also checks a definition between fields.
This proof concerns the specification. Both files passed upstream Agda with
safe double checking and all four ag2o modes.

Keep all 37 source cases and the 3,000 generated eta checks in their
original order in records_test.exe. Keep the dump mode in that executable
for replay. The original progress trace matched. The 17 proof controls
and nine replay tests passed.
