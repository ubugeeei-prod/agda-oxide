# Admit repeated transport comparisons by their observed cost

Keep [transport prefix reuse](1411_eval_jit_transport_prefix.md) in
the private TrustedEval driver. A read-only inspection may start
observing after 32 consecutive short ordinary comparisons. Split
its table by binder level parity and the presence of a variable
lambda body in either family. Each of the four rings retains at
most eight immutable versions.

## Why use the completed cost

The [survey and trials](../bench/history/2026_12_15_eval_jit_warmup/README.md)
found 7,404 visits in Quiver inspections that never installed a
version. Counting visits alone admitted many of those inspections.
A warmup sample reuses the existing installation limit of 1 to 64
ticks. Of the tested run lengths, 32 was the shortest that kept the
seven other roots cold. It retained 800,785 of 800,812 hits on Woset
with the previous table. This is a workload heuristic.

Count only the completed level and family comparison, excluding its
continuation. Suppress nested samples. Reset a cold run on failure
or an out-of-range cost. Keep no warmup keys and give no credit for
a warmup sample. No comparison is omitted until the usual observer
and guards succeed. Neither the installed checker nor RuntimeJIT
uses this experiment.

## Pay for lookup as well as reuse

Warmup alone raised Woset instructions by 0.26%. At steady state,
unrelated shapes and adjacent binder levels competed for slots.
One ring of 32 admitted more hits than a ring of four at the
cost of a longer scan. Four independent rings reached 1,034,610
hits with at most eight probes. Selector collisions affect eviction
only. Check the entire key, aliasing, phase and resources on every
hit. The bound per inspection is now 128 direct operand references.

At 100M steps Woset retired 0.67% fewer instructions, allocated
1.04% fewer bytes and used 3.20% more peak RSS than the preceding
driver. This run exhausted its budget. The other roots showed no
consistent speedup. The differential checks exercise actual native
comparisons, while the specification assumes a stable read.

Can we keep the most valuable comparisons with fewer references?
Measure the lifetime and size of retained graphs separately from
allocation and RSS before raising the limit. Can a bounded sample
of misses also identify inspections with many short but unique
prefixes?
