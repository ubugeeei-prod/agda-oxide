# 2298. Compare both Boolean branches on a projected square

After aligning the implicit arguments in [2296](2296_implicit_fields.md),
[Group.Base line 244](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L244)
compared a function split on Bool at a neutral input against its
specified endpoint. That left the application stuck.

Reuse the constructor comparison for a relevant field split on the
Boolean builtin. Require the compiled tree to split on that argument
and match every constructor with its arity. Keep the other interval
generic while comparing the entire edge at each Boolean.

The regression failed on a square at the identity function. Agda 2.8.0
and all four evaluators accept it and reject a changed Boolean on either
arm, a missing arm and two perturbed open edges with correct corners.
Group.Base now reaches line 434, where an outer natural split determines
the field domain. No additional module is counted.

[Control measurements](../bench/history/2026_12_16_boolean_edges/README.md)
include the extra work for an unsplit Boolean function.
