# 2719. Local definitions in a reflected proof operand

A local definition can capture a clause slot that a constructor pattern
has already defined. Quotation drops the module arguments of a reference
inside its own module. When recovering a proof operand, keep that exact
prefix in the checked term. Require each variable in order, stop at
the first mismatch or the visible parameter count and remap all other
arguments as before. The final conversion check is unchanged.

Agda 2.8.0 and the release accept the marked call under a Bool split
and reject the wrong endpoint. Data.Nat.Solver reaches its final macro
on line 310 from line 129. Arithmetic exclusions remain open. See the
[control](../bench/history/2026_12_19_captured_clause_parameters/README.md).
