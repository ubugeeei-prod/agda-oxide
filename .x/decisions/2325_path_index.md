# 2325. Infer path clause bodies at their original indices

At line 86 of Cubical.Data.Int.Divisibility (f92da774), splitting on an
integer in earlier clauses erased the index needed by the path clause.
In the regression, both nonzero cases of F reduce to Nat. Comparing Nat
against F ?m separately at those leaves loses the evidence F m provides
for ?m when m is still a variable.

Extend [own-context checking](1351_clause_bodies_in_their_own_context.md)
to plain path bodies. Match the fields of the same path constructor when
building a candidate substitution. Keep the conversion checks on every
instantiated argument and the target. A failed match still checks the
body at the leaf. Rewrites, forwarded arguments and clauses introducing
extra local bindings retain leaf checking.

Check both endpoints of the substituted body at every leaf, when earlier
clauses can compute. Agda 2.8.0 and all four evaluator modes accept the
21-line example and reject both repeated-endpoint variants. The test
requires the diagnostic to identify the wrong end. With the original
index inferred, the small example takes 540 steps and reports resource
exhaustion at 539. The larger example takes 1,457 and exhausts at 1,456.

The library file advanced to a separate motive inference failure at line
301. No new root counted for this change. See the
[measurements](../bench/history/2026_12_16_path_index/README.md).
