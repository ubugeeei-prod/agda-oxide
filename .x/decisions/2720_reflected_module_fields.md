# 2720. Preserve applied record fields in restricted path goals

A solver matching the name of a projection must see the original field
after opening an applied record module. In the checked result of a direct
clause, expand the compiler's bound field copies once their entire module
prefix is present. Keep ordinary definitions opaque. Accept a suffix of
exposed slots in telescope order after the module parameters. Each slot
must still be a variable, and the instantiated result must convert to
the inferred goal.

Under projection exclusions, expose a representable checked PathP.
For the builtin homogeneous path, evaluate the relation on fresh variables
and substitute the written endpoints. This preserves the operations inside
each endpoint for the solver. Withheld arguments retain their existing
restrictions. The final proof still goes through unification.

The small applied-module example and its wrong-field variant agree with
Agda 2.8.0. See the [category solver checks](../bench/history/2026_12_19_cubical_mini_category_solver/README.md).
Excluding builtin arithmetic functions remains a separate problem.
