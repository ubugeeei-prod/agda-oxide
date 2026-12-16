# Defer either projected family until conversion

Keep the installed evaluator and RuntimeJIT unchanged. In the private
TrustedEval driver, use the [active projection scope](2227_projection_scope.md)
to route the remaining read-only lambda pairs to
[`Projected_family.select`](../../agda-oxide/jit/eval/projected_family.mli).
A scope can outlive its last useful plan. Only a successful, live guard
can discharge a conversion.

## Why this boundary

On the [600M Simulation prefix](../bench/history/2026_12_16_projection_consumers/README.md)
6,564,729 of 7,153,498 earlier hits supplied one side of a lambda
comparison. The other opening cost zero steps but allocated an applied
datatype with a projected parameter. In 6,517,908 cases conversion
consumed it in one step. Leave the path calculation alone. Avoid the
opposite construction when the kernel would take that one-step rule.

Extend the [earlier reader](1445_inspection_costs.md) in two ways.

* Select at most one side in constant time, preferring the previous
  right candidate. Both orientations train the same five integers.
  Allow eight matching one-step comparisons in the first 32 eligible
  visits to activate the rule. A cold call opens the right side first.
* A capture can separate the receiver and the repeated parameter.
  Use one forward walk of at most 32 slots. Peek at the two live
  operands and skip the others without demand. Keep the original
  projection, datatype, rigid levels and scope checks.

Only the inert opening may be deferred. The other opening still
runs once, covering the shared depth requirement. Pass the live
inner closures to the kernel in left-to-right argument order.
Charge the original step on fusion. Otherwise restore the current
deferred value and call conversion once in the same order. This
preserves replay requests and resource exits. No family or equality
result survives the call. The [Agda model](../../agda-oxide/jit/eval/projected_family.agda)
assumes an inert opening and sound kernel rule. The
[native suite](../../agda-oxide/jit/eval/projected_family_test.ml)
checks the actual guards, order and failures. This follows sections
14.5–14.7 and 22.4 of the dependent JIT language specification v0.1.

## Evidence and next question

The first build fused 9,824,269 comparisons on that prefix. Of these,
6,517,824 directly followed a projection hit. The rest came from
other openings in active scopes. The 46,821 seven-step comparisons
remained ordinary. After the checker update at `bf7fba44` the same
limit reached a different state. Within that build the two variants
agreed on the stop and the new reader cut median retired instructions
by 0.98% and allocated bytes by 2.22%. Neither prefix completed the
module. The three completed controls created no family profiles and
had small instruction changes of both signs in repeated runs.

The next question is whether the remaining relation closure and
extended environment can be skipped without duplicating the kernel's
capture checks. Price that change against this reader, including
the 158,625 resumed conversions in the updated prefix.
