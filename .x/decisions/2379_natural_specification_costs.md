# Natural-number specification costs

The [self-hosting report](../bench/history/2026_12_16_self_hosted_specifications/README.md)
measured ag2o behind Agda 2.8.0 on `lib/natural` and `lib/nat128`. Both
costs came from eager evaluation of something Agda never reduces.

## Kernel re-check of with-function types

`Kernel.core_infer` evaluated every argument of an application to
instantiate the codomain. With-abstraction quotes the context in normal
form, so in `natural_digits.zero-empty` the type of `p` reads back as
`256 * (r + 256 * decode rs)` unfolded: 65,536 nodes, nested 512 deep.
The kernel then re-evaluated each subterm once per enclosing application.
A non-dependent codomain never reads its argument, so the kernel now
instantiates it with a placeholder after checking the argument. A file
with the literal at 256 went from 3.09 s to 0.33 s; at 1024 it did not
finish in ten minutes before. The normal form itself remains; Agda keeps
the context unreduced.

## Closed proofs

`nat128`'s `two-bytes = refl` evaluates `of-digits`, whose with-function
matches the record returned by `scale`. Its field `conservation` is a
chain of rewrites (`*-comm 256 10` and others) that the eager evaluator
ran in full, about four million additions, although nothing reads it.

Under `--safe`, a closed term of an inductive type reduces to a
constructor: every function is total, nothing is postulated and no type
is non-positive. If the result type has exactly one constructor and that
constructor has no fields, a call whose arguments are closed values
evaluates to it. [`Eval_canonical`](../../agda-oxide/semantics/core/eval/eval_canonical.ml)
returns it without running the clauses when all of these hold:

- the function's group passed termination checking in a `--safe`
  session, which records it on the global (`Single_result` with the
  constructor and the number of arguments before the result);
- the call has exactly that many arguments, and each is built from
  literals, constructors, datatypes, sorts and closed levels, within 4,096
  nodes; a variable, metavariable, lambda, Pi type, stuck or pending call
  refutes;
- every definition the clauses can reach is a recorded function that is
  visible and has its clauses, a datatype, a constructor or a level
  operation, within 65,536 nodes; a postulate, another primitive or a
  metavariable refutes. The answer is cached per value of
  `retractions`, which sealing an abstract or opaque definition and
  withholding clauses during termination or positivity checks advance;
- evaluation is plain: unique inference, no operand capture, no active
  rewriting, no Cubical faces.

`nat128` went from 5.0 s to 0.05 s locally and from 3.24 s to 0.02 s on
a Testbox. Outside `--safe` nothing is recorded, so a postulate, a
non-positive type or `--type-in-type` cannot make a non-canonical proof
look like `refl`. An abstract proof outside its block and a proof through
a postulate are rejected as Agda rejects them (`f != refl`).

[`eval_canonical.agda`](../../agda-oxide/semantics/core/eval/eval_canonical.agda)
proves that the closedness test admits no variable and that a confirmed
reachability walk reaches only allowed definitions. Canonicity is a
property of the type theory and is not proved there.

## Remaining

`natural.ToString.render-value` still costs about 2 s: the symbolic
`pow 9` unfolds into a large normal form that conversion, meta solutions
and termination checking all traverse. Folded readback
([decision 2308](2308_folded_readback_trial.md)) addresses that class.
