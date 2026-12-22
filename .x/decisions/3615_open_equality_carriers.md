# Reflect constructor endpoints with an open equality carrier

A constructor may leave a parameter of its datatype open. Checking
an equality built from two such constructors can still determine
both endpoints before a later unification determines the parameter.
The [checked hole](3608_checked_equality_holes.md) already stores
the domain. If full reflection is unavailable, use its checked
constructor fields in the original context and keep incomplete
arguments opaque. Require the same hole, conversion to the inferred
type and ordinary reduction without rewriting.

The regression builds a fresh equality of two right injections.
Agda 2.8.0 with double checking and all four release evaluators
expose the right constructors to inferType and report the requested
error for a left tag. Previously the quotation was withheld.
Separate probes reject a proof with unequal payloads and reject a
discarded goal whose carrier still has an unsolved parameter.

The pinned Propositional file still stops at 193:39. Can reduce
also preserve the endpoints when the carrier is not available
for inspection? No file is credited.

See the [control measurements](../bench/history/2026_12_23_open_equality_carriers/README.md).

Repeat the Function-universe comparison in both orders after the
8.5% increase. The direction changed between repeats. Keep the raw
measurements and revisit the timing on an idle machine.
