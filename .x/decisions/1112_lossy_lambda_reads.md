# Share completed lambda comparisons within a single read

The final image comparison after solving two retained call spines
is read-only. Give it the same bounded lambda inspection as the read
of a partial spine. Allocate a fresh inspection per trial and discard
it before any further assignments. Disable reuse during rewriting and
operand capture. Never replay the final read as a solving comparison.

When comparing captured environments, match the original call head,
the complete spine and the reduced image. The bounded comparison
falls back to ordinary conversion on a miss. The tests distinguish
all three inputs and exercise both matching and different images.

[GroupPath measurements](../bench/history/2026_12_13_path_helpers/README.md)
show progress through the first induced group. The second construction
still exhausts the budget. A failed full check now does more work and
uses more peak memory. The cost of nested transports remains open.
