# 1359. Compare universe levels in the direction of type checking

Under `--cumulativity`, a term whose type is `Set a` can check at
`Set b` when `a ≤ b`. Function domains compare in the opposite
direction to their results. Parameterized datatypes still compare their
arguments for equality, so `List Set` and `List Set₁` stay distinct.
The same sort ordering covers the coercion from `Set` to `SSet` under
`--two-level`.
[Agda 2.8.0 manual](https://agda.readthedocs.io/en/v2.8.0/language/cumulativity.html)

Use the existing normalized maximum to decide a level inequality and
the existing equality queue when the comparison is blocked. When a
metavariable supplies the upper bound, try assigning it to the maximum
of the lower bound and a fresh level in its own scope. Another check
can still increase that fresh level. Default it to zero only when its
remaining constraints permit zero and no open term metavariable still
depends on it in its type. Preserve the defaulting information through
pruning and generalization. An explicit mutual block settles these levels
after its declarations have contributed their bounds.

Constructor parameters still have to match the declared datatype
parameters. Let that comparison constrain the inferred levels before
checking the universe of a generalized constructor.

The owned suite checks upward coercion, a type family returning a
function with an argument-dependent arity, invariant list parameters
and the coercion into `SSet`. The new native checks exercise several
lower bounds, a larger level required by the result and a bound supplied
by a later declaration in a mutual block.

The upstream `Cumulativity.agda` and `CumulCat.agda` examples still
leave universe metavariables open in generalized signatures. The
comparison with pinned Agda and the equal-output measurements are
recorded in the [benchmark history](../bench/history/2026_12_14_universe_cumulativity/README.md).
