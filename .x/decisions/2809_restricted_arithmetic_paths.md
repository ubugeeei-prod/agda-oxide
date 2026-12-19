# 2809. Compare arithmetic paths under restricted reduction

Cubical Mini's natural solver excludes addition, multiplication and
the literal conversion projection. It needs to see the operations
in both endpoints. It then checks that a PathP is the homogeneous
path on those endpoints before constructing its proof.

Follow the distinction in Agda 2.8.0's
[tcUnify](../fixtures/git/agda/src/full/Agda/TypeChecking/Unquote.hs).
It checks each side with ordinary reduction, then compares them
under the requested restrictions. Preserve the written endpoints
when reducing a path. For this additional comparison require a
constant natural family. Expand at most the homogeneous relation
and its syntax alias through plain transparent clauses with no
rewrite rules. Require identical syntax for the whole resulting
path before continuing to the ordinary equality check. Leave other
comparisons subject to the fresh goal rule.

Keep the bounded exclusion list. Only the arithmetic builtins and
the registered natural literal converter qualify for the additional
TC operations. Require non-normalising quotation, restrict checkType
to a fresh unknown and restrict unquoteTC to natural variables and
literal conversion applications. The final solution still goes
through noConstraints and ordinary proof checking.

The new native test and Agda agree on the two aliases and reject
replacing the excluded sum of one and two by three. The solver now
checks its final example. The dependent pair in Data.Nat.Order.Base
still needs a separate source for its second argument's type.

[Package evidence and control](../bench/history/2026_12_19_cubical_mini_natural_solver/README.md).
