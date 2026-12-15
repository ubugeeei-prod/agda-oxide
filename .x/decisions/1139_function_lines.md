# Recover a function path behind a split

In Cubical.Data.Nat.Lower a function path computes by splitting
on a variable. After application the named path looks like a stuck
helper. Trying to abstract the helper alone loses its original type.

When the same explicit Pi body has one capture on each side,
look only at new, unguarded constraints comparing the captured path
at the fresh interval and function argument. Require the meta's
arguments to be earlier rigid variables. Check the named path's type,
including both endpoints, in read mode. Use normal scoped assignment
inside a trial and replay the observation in read mode before committing.
The ordinary retry still owns every postponed constraint.

[Tests](../../agda-oxide/semantics/elab/constraints/metas_test.ml) cover two
observations, both mismatched endpoints, a constant family and a
fixed argument. More general closure environments remain open.
See the [paired controls](../bench/history/2026_12_14_function_lines/README.md).
