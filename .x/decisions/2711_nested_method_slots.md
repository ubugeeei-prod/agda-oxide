# 2711. Nested method arguments after a clause split

A constructor pattern can leave gaps in the list of variables used
to instantiate a level meta. Compare the two lists of rigid arguments
in lockstep after removing the new innermost argument. Require the
same strictly decreasing slots on both sides. Keep the function goal,
level join and freshness checks and retain the pending equations.

Agda 2.8.0 and the release accept the split identity eliminator and
reject the wrong result and the ambiguous variant without overlap.
The previous build left the positive case blocked. Cubical Mini's
truncation properties now reach line 163 after line 67. How should
the subsequent function-like notation expose its next binder? See the
[control](../bench/history/2026_12_19_nested_method_slots/README.md).
