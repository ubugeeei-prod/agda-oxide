# Inline substitution keeps scope

Termination checking looks through INLINE functions by substituting a
call's arguments into the function body with `Termination.substitute`,
which shifts each argument under the body's binders with
`Termination.shift`. A wrong index would make the checker compare the
wrong call arguments. An escaped or captured variable would compare
calls in another scope. An out-of-range slot would raise
`Invalid_argument` from the checked array read.

[`termination.agda`](../../agda-oxide/semantics/elab/datatypes/termination.agda),
module `InlineSubstitution`, models a term with one constructor per
shape that the two functions treat differently. These are variables,
atoms, lambda, pi, application, and a single child without a binder,
which covers projections and sort levels. It models `shift` and
`substitute` with the same guards and arithmetic as the native code and
proves:

- `slot-inside`: the slot `count - 1 - (index - depth)` that is read
  lies in `[0, count)`.
- `shift-zero`: shifting by zero is the identity.
- `substitute-weakened`: substituting into a term weakened past the
  substituted variables gives the term back.
- `shift-scoped` and `substitute-scoped`: a body scoped over
  `count + n` variables, with arguments scoped over `n`, gives a result
  scoped over `n`.

The model assumes that OCaml's `-` matches truncated subtraction, which
holds because the guards keep each difference nonnegative. It leaves
out binder names and visibility, the inlining decision, and head-redex
reduction. This is a specification proof about the model. It is not a
refinement proof of `termination.ml`.

The executable conformance test "should substitute inlined arguments
without capture or escape" calls `Termination.shift` and
`Termination.substitute` on terms with every binder shape for up to
three arguments. It checks both properties.

## `occurs` decides whether an argument survives

`unfold_inline` refuses to substitute when an argument that holds a call
would be dropped, and `occurs count index body` makes that judgment. The
same module models `occurs` and proves, for `index < count`:

- `substitute-ignores`: if `occurs` is false, the result is the same
  whatever the argument at `index` is.
- `substitute-keeps`: if `occurs` is true, the result contains the
  argument at `index`, shifted by the binders above the place where it
  was substituted.

So an INLINE look-through can only remove a call that `kept` does not
mark. The executable conformance test "should keep exactly the
arguments that occurs reports" substitutes a distinct marker for each
argument and checks that each marker appears in the native result
exactly when `Termination.occurs` holds.
