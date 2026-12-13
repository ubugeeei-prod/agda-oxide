# Restrict an inherited codomain and its universe together

Graded Type Theory's `cong-sym` generalizes the function being applied.
The codomain is inferred under the equality argument and then pruned
to the outer scope. Its fresh universe argument must follow it. Reuse
level restriction only for an actual level metavariable and check that
no local binder remains. Settle constraints after inheriting new variables
so the function's level is fixed before freezing the signature.

The positional telescope test agrees with Agda 2.8.0. Exchanged levels,
a false proof and an escaping local level are rejected. The last example
still reports a missing sealed signature where Agda reports unequal
sorts. Removing the extra settlement compiled but failed the positional
test with an unsolved constraint. The original PropositionalEquality
module passed all twelve definitions without changing opaque checking.
