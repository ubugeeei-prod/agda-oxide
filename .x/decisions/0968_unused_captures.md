# Keep unused captures out of stuck call comparison

The standard library's `scanl⁺` helper lifts `let fex = f e x` to
a definition with eleven arguments. The body reads only three. Treating
all eleven as uses made the outer accumulator and list affect conversion
at Data.List.Scans.Properties:55.

This also hid a missing solution. For `g a zero = zero` and
`g a (suc n) = let m = n in m`, the equation `g _ y = g x y` incorrectly
supplied `x` for the hole. The [argument polarity rule](0514_stuck_call_arguments.md)
must leave that hole open, since the value of the first argument is
irrelevant to this comparison.

Follow one fully applied, visible, non-builtin alias with no rewrite
rules. Traverse the applications and binders together, charging work
per position up to the existing argument limit. Compute unused positions
with alias traversal disabled. This includes the dependencies of later
used parameters and the result. Continue the caller's occurrence check
on the remaining arguments. Partial applications, nested aliases,
matches and sealed definitions keep their conservative treatment.
Propagation through longer paths in the occurrence graph remains open.

Agda 2.8.0 double-checked Data.List.Scans.Properties and
`NonvariantArguments.same-capture` in the
[specification](../../agda-oxide/semantics/core/unify/unify.agda).
All four agx modes checked both sources (8 and 933 definitions).
Across eight reduced programs, Agda and all four modes agree on the
four accepted and four rejected cases. The cases compare distinct
inputs and test for an unresolved argument under both a local let
and an explicit helper, with both used and unused parameters.

[Paired measurements](../bench/history/2026_12_13_unused_captures/README.md)
record the cost on Data.List.Properties.
