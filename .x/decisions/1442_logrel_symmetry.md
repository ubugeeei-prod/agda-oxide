# Settle projected arguments after mutual definitions

A projected argument such as `fst (go k)` may be stuck on a forward
reference. When the clauses for `go` arrive it may become a neutral
term or reduce to a concrete constructor. Pruning an argument of a
metavariable before that distinction is known loses information.

In a top-level mutual group defer a body range only for an unguarded
equation with a flexible side applied to a projection blocked on a
different pending function. Keep any signature ranges with that body.
Recheck them at the end of the group before running termination
analysis. Existing cumulative groups and nested declarations keep
their own handling. The regression checks a neutral split, a constant
result, an unsolved argument, a type error and a recursive call that
fails termination.

For two stuck calls, try exact agreement of their unforced spines
before inspecting occurrence information in the clauses. Use the same
graph comparison as for closure captures, bounded to 64 steps, with
no retention of new pairs. Disable this probe while rewriting,
capturing operands or outside unique call inference. A miss leaves
the ordinary comparison in charge, including erased arguments.
Never use the probe to assign a metavariable.

The [measurements](../bench/history/2026_12_15_logrel_symmetry/README.md)
include a stable control, negative cases and the original failing
module. Can later conversion imports fit the same default step budget?
