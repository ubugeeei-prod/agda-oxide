# 2859. Apply the result of a higher inductive recursor after composition

When a parameterized recursor splits on a box and returns a
function, retain the final argument until after the generated comp
clause. Passing it directly to each wall would skip transport of
the argument along the domain. Use the existing function rule for
this step.

Require a nondependent arrow between saturated applications of
the split datatype. Recover the two levels from their respective
telescopes and use their maximum. Keep dependent arrows, multiple
pending arguments and sealed primitives outside this case.

The reduced example for the nested recursors in PinSn now agrees
with Agda. The full winding computation at line 271 remains open. See the
[measurements](../bench/history/2026_12_20_cubical_function_section/README.md).
