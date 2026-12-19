# 2803. Check an action on an instance field after its carrier is known

In Cubical Mini's `Order/Semilattice/Meet.agda`, the line starting
with `f # ⊤` in `pres-tops` has two possible actions. A monotone map
can act on an object or on a proof of order. The notation for the
top element also needs its carrier. Eagerly checking the expression
assigned its unknown result family to an index of composition and
blocked the choice of transitivity witness.

A fresh Agda 2.8.0 check with `-v tc.instance:15` selected the
transitivity of Q for the innermost step before selecting the action on
objects and P's top element. In a Cubical operand, postpone the binary
operator tree if its last operand is a copied field with an instance
receiver and its expected type is an open meta indexing a pending
instance. For the parenthesized three-atom form save the inner operator
tree and operator token as for the unparenthesized form. The ordinary
retry must check the entire expression and resolve both instances.

Agda and the release checker accept the mixfix and prefix examples in
the regression and reject changed endpoints. The previous checker
reported an unsolved constraint on both positives. Larger parenthesized
expressions retain the existing scheduling rules.

[Package checks and controls](../bench/history/2026_12_19_cubical_mini_meet_semilattices/README.md)
