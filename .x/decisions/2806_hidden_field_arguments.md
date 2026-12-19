# 2806. Separate hidden field arguments from the copattern receiver

In Cubical Mini's Order.Complemented the field tactic asks for a
proposition about two implicit elements. The auxiliary's type has
already expanded the proposition into a path. Recover the checked
family as in [2768](2768_copattern_goal.md) even when the clause
context extends the parent telescope.

Count plain parent binders in the signature for eager records or
in the tree leading to the [lazy leaf](2793_local_copattern_macros.md).
Weaken the result into the full context. Apply the parent only to
that prefix when projecting earlier fields. Substitute the remaining
variables for leading implicit field binders in the same pass that
substitutes record parameters and projections. Decline recovery at
a split, a nonvariable slot or a mismatched binder. Retain the owner,
direct goal and conversion checks.

Agda 2.8.0 and the native tests agree for both record modes. With
one parent argument and two hidden field arguments the earlier
projection receives the parent applied to index two. The family
receives index one. Asking for index zero raises the macro's error.
Explicit field arguments and instance patterns remain outside this
extension.

[Package evidence and control](../bench/history/2026_12_19_cubical_mini_complemented/README.md).
