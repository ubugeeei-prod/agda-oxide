# 3129. Carry specialized fields into a with-function

Rebinding a whole pair in a with-function can forget that a prior
match fixed its nested carrier. For a plain split on a refined pair,
recognize the surviving witness and function by their projection
paths. Require two live eta records, a closed datatype carrier and
a convertible function domain. Pass the original projections from
the parent, then rebuild the pair from typed binders in the helper.
Retain the regular abstraction for other shapes and equations.

What information is missing when inferring the implicit argument of
the dependent first projection? See the
[measurements](../bench/history/2026_12_21_refined_pair_abstraction/README.md).
