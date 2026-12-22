# Retain caller arguments across closed tactic wrappers

A wrapper can supply two arguments and pass only the second
to a tactic. The [closed alias check](3609_closed_tactic_prefixes.md)
then loses even the syntax supplied by the caller.

When that check fails, strip the caller's applications against the
actual spine and plain binders. Evaluate the closed function name
alone. Require a partial application of the very same target with
exactly the remaining ordinary arguments and one final hole binder.
Do this only outside demand evaluation and rewriting. Retain the
caller operands alone. The values of the fixed arguments give no
evidence for their syntax or order.

On a wrapper that discards its first argument, Agda 2.8.0 with double
checking distinguishes a caller's `id 4` (tag 1) from `4` (tag 2).
All four release modes agree, including rejection of tag 2 for the
application. Previously both operands were withheld. The nine-name
control still gives 121 and rejects 211.

Propositional.agda still stops at 160:18. How much of the inferred
type of a lambda argument is recoverable from checked syntax? No file
is credited.

See the [control measurements](../bench/history/2026_12_22_tactic_caller_arguments/README.md).
