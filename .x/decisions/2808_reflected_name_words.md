# 2808. Compare repeated word projections of quoted names

Cubical Mini compares reflected names through the two words returned
by `primQNameToWord64s`. The numeric codes depend on Agda's internal
identifiers. Keep both words opaque as in [0517](0517_reflection_builtins_and_name_literals.md)
but distinguish this checked primitive in the core. Retain its signature
check when binding the injectivity primitive.

Natural equality can return true when both operands convert the same
component of the same quoted name to a natural. Require the same
primitives without rewrite rules and a name literal on both sides.
Leave open names, different components and different names stuck.
Even distinct names can share one component. In an Agda 2.8.0 probe
the first words of Nat and Bool agreed. We cannot infer that equality
from distinct global identifiers here.

Agda and the tests accept both repeated components. They reject a
false answer for the first, equality of the two components of the
tested Nat name, and reflexivity by computation on a variable name. See the
[control](../bench/history/2026_12_19_reflected_name_words/README.md).
