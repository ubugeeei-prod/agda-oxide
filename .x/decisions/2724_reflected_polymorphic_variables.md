# 2724. Polymorphic variables in reflected arguments

A reflected variable with no arguments can already have the
polymorphic type expected by an argument of a generated declaration.
After scope and relevance checks, preserve the variable when the
expected type starts with a hidden binder and conversion confirms the
entire type. Keep ordinary application checking for every other case.

Agda 2.8.0 and the release accept the higher-rank argument and reject
the variant returning Nat instead of its type parameter. The preceding
checker inserted the implicit argument even in the positive example. See the
[control](../bench/history/2026_12_19_reflected_polymorphic_variables/README.md).
