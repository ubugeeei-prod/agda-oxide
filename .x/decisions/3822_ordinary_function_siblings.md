# Reuse completed sibling functions on ordinary retries

Opening the wedge in Diagram.End.Fubini repeats three expensive lambda
checks on paths 67 through 69 while other obligations are still pending.
Two siblings cannot retain the third result. Keep the parent prefix and
use the six low bits of a negative witness's magnitude to remember which
of its first six children finished. Later children can still occupy the
single positive slot. The obligation retains no additional values.
[The membership model](3821_checked_sibling_membership.md) covers the
set operation, leaving the machine encoding to executable tests.

On ordinary retries, also admit a lambda checked against an exposed Pi
in these six positions. Charge the first comparison in full. Require
success, at least 65,536 steps and unchanged depth, retraction count,
pending equations, argument reads, solutions and meta count. Retain the
plain store restrictions and match generation, retractions, completed
globals, depth and parent before a hit. Overflow still disables reuse.

The regression failed on the old checker. All four evaluators now pass
the incomplete check, retraction, parent change, seventh field and path
overflow cases. The release metas suite passed 212 cases. The combined
check passed 804 safe specifications and 9,013 native tests.

The reference checker moved from 72:7 to 115:33 at the same budget.
The later failure used more CPU and slightly less peak memory. It earns
no coverage. Can we avoid expanding the same proof during implicit
argument comparison in the dinaturality equation?

See the [control measurements](../bench/history/2026_12_24_ordinary_function_siblings/README.md).
