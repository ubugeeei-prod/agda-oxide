# Reflecting the applied function domain

In `sub-less {suc a} {b} (by a<b)` the tactic inspects the type
of the proof argument. Its checked domain retains the ordering
projection that evaluation would reduce. Locate the macro inside
parentheses, substitute the preceding arguments into the checked
telescope and require conversion with the inferred goal before
reflection. Withhold substitutions containing a non-variable slot.

For an operand whose domain has already been forced, identity of
the type may be lost. Allow conversion only for the run's original
hole in its original environment. The first reflected hole precedes
all fresh holes made by the tactic. Preserve the clause identity rule.

Agda 2.8.0 and Ag2O accept the parenthesized equality proof. The
91 metaprogramming cases and the reflection differential pass. The
inner tactic now checks. Quoting the outer proof still encounters
an unresolved metavariable at line 26 of Numeric.Nat.Properties.

See the [control measurements](../bench/history/2026_12_18_operand_domain/README.md).
