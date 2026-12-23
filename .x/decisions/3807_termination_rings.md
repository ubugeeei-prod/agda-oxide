# Prove descent directly at every size

[3338](3338_strict_cycle_witness.md) looks for one argument per function that
descends around every cycle, in time linear in the calls. It ran for 128 to 512
calls. A shorter ring closed its call graph instead, which is cubic in its
length, and a longer one exhausted the edge limit of the closure.

It now runs from 16 to 16,384 calls. Its work is bounded by 1,024 units per call
up to 131,072, the former bound, and by 64 units per call beyond 2,048 calls.
When it finds no such argument, the graph is closed as before.

Deciding size-change termination is PSPACE-complete (Lee, Jones and Ben-Amram,
POPL 2001), and Ben-Amram and Lee give a polynomial criterion that covers the
common cases (TOPLAS 2007). The search here plays that part: it only answers
when descent is certain.

A randomized test compares it with the closure on graphs of up to five
functions. [Measurements](../bench/history/2026_12_23_termination_rings/README.md).
