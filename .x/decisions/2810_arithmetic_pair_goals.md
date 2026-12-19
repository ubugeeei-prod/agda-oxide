# 2810. Reflect arithmetic goals in dependent pairs

A solver in the second component of a dependent pair needs the
family applied to the written first component. In Cubical Mini's
natural order this family comes from a relation whose definition
uses a notation projection. Reading back the reduced type can
compute a sum or lose the original syntax of an operand.

Use the clause signature only in the direct variable context. For
a relation apply its head to distinct rigid variables, require the
builtin Sigma and a lambda with a capture list consisting solely
of those variables. Substitute the recorded arguments and the
first component together. The existing conversion test still checks
the result against the tactic goal. Under [arithmetic restrictions](2809_restricted_arithmetic_paths.md)
also allow unquoting a bare natural literal at the natural type.

The macro test observes a sum of the outer variable and the first
component. Agda 2.8.0 and the processor accept two and report the
macro's error for three. Captured computed values remain unsupported. See the
[control](../bench/history/2026_12_19_natural_pair_goal/README.md).
