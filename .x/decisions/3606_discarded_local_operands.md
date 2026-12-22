# Skip an operand that a local function never reads

A user reported exponential time for an eliminator whose step function
ignores the recursive result:

```agda
elimN P z s (suc n) = s n (elimN P z s n)
```

`cmp 22 25`, two nested uses of `elimN`, took 9.2 s and `cmp 26 29`
exhausted the budget. Agda checks `cmp 300 303` at once. The
[demand plans](1323_demanded_operands.md) skip discarded operands only for a
named callee, and `s` is a variable.

When the head is a variable whose value is a lambda, walk its body before
evaluating an operand that is itself a call. If the bounded walk proves that
the binding is never read, leave the operand uncomputed. A longer body, a
head that is not a lambda, marked inference, operand capture and active
rewriting keep the ordinary order. The operand has already been checked, so
only evaluation work is skipped.

All four evaluators now check `cmp 22 25` in 10 ms and `cmp 300 303` in 9 ms
on the same machine. An operand that is read once per level through another
function can still be computed repeatedly: arguments are not yet suspended
in general, as [1353](1353_operand_type.md) plans.
