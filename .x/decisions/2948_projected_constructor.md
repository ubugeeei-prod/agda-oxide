# 2948. Resolve the projected constructor target before checking its lambda

When an instance projection supplies the target of a constructor with
a lambda argument, specializing the lambda before selecting the instance
can lose the hidden arguments of its domain. Attempt only the pending
instance at the head of the projected target. Use its datatype parameters
through the ordinary constructor check. If search cannot resolve that
instance, leave the previous behavior in place.

The reduced example and a mismatched successor index agree with Agda
with double checking. Lint and 1,254 named cases passed. Can the two
remaining Cubical Mini roots recover the checked syntax passed to quoteTC
inside a declaration macro? See the
[measurements](../bench/history/2026_12_21_projected_constructor/README.md).
