# Defer both projected datatype openings when their live inputs agree

Keep the [one-sided reader](2241_family_captures.md) as the fallback
for a second opening that needs evaluation. On a hot pair, use the
same five observed integers to recognize the same inert datatype on
the other side. This is a TrustedEval experiment in the read-only
inspection. Retain the current admission window and the 32-slot limit.
The private driver still runs after other Glue and projection rules.
There is no change to RuntimeJIT or to default dispatch.

## Price the remaining work

In the [600M Simulation census](../bench/history/2026_12_16_relation_residual/README.md)
all 158,625 resumed conversions took seven steps apiece. Every live
receiver lay in slots 33–40. Checking these positions more deeply in
EvalJIT and charging the usual single step would change the reference
budget. The entire conversion cost was only 1,110,375 steps.

The cost meter also exposed work with zero fuel cost. On 1,461,953
successful pairs the partner constructed the same kind of application
that the reader had just deferred. Each partner could avoid a spine,
projection, lambda, closure and list extension. This reuse needs no
second history, generated version or saved operand.

## Conditions and failure

1. Keep the [selection and training policy](2238_projection_consumers.md).
   Check the selected datatype and current rigid inputs. A partner with
   a different head, projection, rigid levels, shape or unavailable
   inputs takes its original opening exactly once.
2. The [kernel guard](../../agda-oxide/semantics/core/unify/unify_spines.ml)
   now receives a partner body, list and optional point. Keep the
   established argument order. An already opened partner reads its own
   list. Two unextended lists can share a receiver index only if both
   positions agree. Otherwise read each capture independently.
3. Preserve one depth entry and exit for two inert openings so the
   block bound and depth mark advance normally. Spend the conversion
   tick only on a positive decision with available fuel. On a negative
   decision rebuild each deferred operand from its own current inputs
   and call conversion once. Propagate exceptions without a retry.

This follows sections 14.5–14.7 and 22.4 of the dependent JIT language
specification v0.1. The [capture lemma](../../agda-oxide/semantics/core/unify/unify_spines.agda)
assumes two valid receiver lookups and proves that a test of the
selected captures gives the same result with or without index reuse.
The [new native cases](../../agda-oxide/jit/eval/projected_family_pair_test.ml)
exercise both orientations, mismatched positions, depth accounting,
restoration and missing inputs. The audit reopens both applications
for each paired decision. This is conformance evidence for the tested
workload.

## Tradeoff and next measurement

On checker `3b2e0161`, the measured allocation saving was 400 bytes
per paired hit less eight bytes per process. Median
instructions fell by 0.0448% on the long prefix and peak RSS rose
by 2.51%. Repeating with the solved-spine changes at `510c558e` saved
0.1030% of instructions and 0.24% of peak RSS on the same prefix. Keep
the change in the opt-in reader for the avoided work. These results
give little reason to enable the driver by default.

Look next at the two shapes of expensive path arguments whose result
is consumed by a projection. Their path expressions took 41,822,919
steps. Determine which parts of those expressions repeat with stable
inputs after the earlier rules, including the first point where
transport or a changed solution requires live evaluation. The cheap
identity consumers of similar syntax need a separate cost estimate.
