# Shorten retention for variable transport comparisons

After [admission](1420_eval_jit_transport_admission.md), keep one
four-entry ring for pairs where either family has a variable body.
Retain two rings of eight for the remaining pairs, selected by binder
level parity. Search newest first. Keep the original guard on the
entire ordered key, including the exact binder level.

The [Woset traces](../bench/history/2026_12_15_eval_jit_retention/README.md)
distinguish three costs. The original rings could store 128 direct
operand references. The graph reachable from a populated table was
typically about 297 KiB. Clearing the active entries freed a median
of only 6.82 KiB after collection. Objects shared with other roots
remain live. Shrinking the table cannot by itself account for the
earlier 33 MiB change in process peak RSS.

## Retain entries according to observed reuse

Only 343 of 450,616 variable hits needed the older half of the
original rings. Other families needed that half for 88,192 hits.
With one short ring across levels the 80-reference bound retains
99.92% of the skipped ticks. Median lifetime of evicted variable
entries fell from 2,302 to 677 ticks. The median live heap change
on clearing fell to 5.13 KiB. Removing all variable versions raised
instructions by 1.32% in a pilot.

Each ring grows without holes and overwrites its oldest entry when
full. A lookup can stop at the first empty slot. Searching newest
first with the new capacities visited 27.37% fewer slots. The
[model](../../agda-oxide/jit/eval/transport_prefix.agda) allows any
search limit given correct guard evidence. The implementation keeps
the same ordinary fallback and observation contract. The driver
remains a private TrustedEval experiment.

## Limits

This change reduces retained operands and lookup work. Across three
runs Woset instructions fell 0.046%, cumulative allocated bytes grew
0.006% and peak RSS grew 0.37%. The run still exhausted its budget.
None of the seven controls opened a table. Avoid claiming an overall
speedup from a change smaller than differences in those controls.

Which checker roots remain live at the process high-water mark? The
next memory investigation should separate the live heap, spare heap
capacity and memory outside the heap at matched fuel positions.
