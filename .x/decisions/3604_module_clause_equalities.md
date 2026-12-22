# Reflect direct equality goals after clause arguments

The second proof in Tactic.By.Propositional supplies a clause
argument in addition to its module parameters. Recover the written
equality from the signature when those arguments are in slot order.
Require the newest slot to still be a variable before taking this
branch. The signature check verifies all remaining slots and conversion
is checked against the actual target.

The first attempt also selected a pattern lambda that had split the
last slot on reflexivity. The captured pattern test failed because
the signature no longer applied directly. Keep that case on the
existing single-pattern path and retain the shadowing check.

With a Nat argument after a module parameter, Agda 2.8.0 with
double checking and all four release evaluators recognize the written
sum, reject a bare variable in its place and reject reflexivity for
the successor. The pinned module passes line 136 and stops at 139:17
when the tactic recurses on an argument. No file is credited.

See the [control measurements](../bench/history/2026_12_22_module_clause_equalities/README.md).
