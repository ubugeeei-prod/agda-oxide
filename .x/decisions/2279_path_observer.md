# Reuse case bodies after a transport prefix veto

[The first path experiment](2271_path_steps.md) excluded 8,198
right openings because another observer held the prefix flag.
A [separate trace](../bench/history/2026_12_16_path_observer/README.md)
distinguishes a live recording from a veto and a warmup sample.
All 8,198 were already vetoed. None needed two live recordings
to share state.

## Decision

Let the private TrustedEval driver start a path opening and dispatch
a child only while Glue is idle and the transport prefix is idle or
vetoed. Keep the enclosing flag intact. It prevents a nested prefix
sample even after the parent has lost permission to save a result.
A live parent still receives ordinary evaluation.

The independent effect counter gives each child a fresh starting
point. An earlier effect in the parent cannot invalidate a later
pure child. An effect inside a capture still vetoes that capture
and all enclosing captures. Merge the child's peak with the outer
mark on both exits. Guard the translated peak and debit the full
tick count on reuse. The [model](../../agda-oxide/jit/eval/path_calls.agda)
proves the successful return under a veto assuming completed pure
calls and input and budget witnesses. The model assumes the driver's
effect and depth tracking. The full hit audit tests those separately.

In [Path_calls](../../agda-oxide/jit/eval/path_calls.mli), admit
observations costing two or more ticks. At one tick admit only an
application. Applying a neutral head can still build a spine. Including
other one-tick bodies added 1,038,036 observations for 157,384 extra
hits. Retain the sampling interval of 128 openings and require actual
reuse for selection. Reduce the table to 32 direct slots. The same
32-input comparison bound and release on both exits apply. Between
openings the profile retains only integer hints.

This rule depends on the actual observer state, repeated calls and
the identity of current environment values. Keep the driver hook
in the [experiment](../bench/history/2026_12_16_path_observer/driver.patch).
It changes neither default evaluation nor RuntimeJIT.

## Evidence and open question

In the 600M Simulation prefix the rule reused 2,857,680 calls,
including 447,064 under vetoed parents. It replayed 4,467,818
additional ticks, preserving the earlier Glue and prefix totals.
All hits agreed with ordinary evaluation, including after integration
with the [retained call changes](2275_unique_retained_calls.md).
Both budgets still ended in resource exhaustion.

Instructions fell 0.69% and cumulative allocation fell 1.17% at
600M. Peak RSS rose 9.29%. The smaller table bounds the number of
roots but did not lower the peak. The updated checker also showed
a higher heap maximum despite fewer words promoted. Before wider
activation, how much of the peak is live data reachable through
entries and how much follows the scheduling of major collections?
