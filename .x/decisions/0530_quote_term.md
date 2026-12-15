# Reflect checked terms with quoteTerm

The second step of reflection support, after
[`0517_reflection_builtins_and_name_literals`](0517_reflection_builtins_and_name_literals.md).
`quoteTerm e` was refused as unsupported.

## Decision

[`Quotation.quote_term`](../../agda-oxide/semantics/elab/reflection/quotation.ml)
follows Agda 2.8.0's `doQuoteTerm` and `Agda.TypeChecking.Quote`. The
quoted expression is inferred, as in Agda, and then:

- Solved metavariables are instantiated. An unsolved one is refused as
  unsupported; Agda postpones the quotation until it is solved, so agx
  rejects some programs that Agda accepts and accepts none that it rejects.
- Lambdas are eta-contracted from the inside out: `λ x → f x` becomes `f`
  when `f` does not use `x`. Agda never contracts the projection of a record
  variable, which it represents as a projection; agx represents it as an
  application of the projection function and does not contract it either.
  Record eta-contraction is not performed.
- Variables keep their de Bruijn indices. A redex, which Agda's internal
  syntax never contains, is reflected as its reduct.
- Each argument carries the visibility and relevance of the binder that it
  fills in the head's type, with quantity ω. agx's core applications do
  not record visibility, so the reflection walks the head's type, as
  bidirectional checking would.
- A constructor's parameters and a projection's record parameters are
  `unknown` arguments of their binders, Agda's `defParameters`. Within the
  module that defines a name, the parameters of that module are left out,
  Agda's `getDefFreeVars`. A new session table records how many leading
  arguments of each definition are its module's parameters.
- A closed level is a number in `lit`; any other is reflected as a term.
  `Setω` is `inf 0`. The strict and interval sorts are `unknown`, as in
  Agda. Prop is not supported by agx yet.

The result is an ordinary term of type `Term` built from the constructors
that the embedded module binds, so conversion compares it structurally like
any other value.

The section of [`quotation.agda`](../../agda-oxide/semantics/elab/reflection/quotation.agda)
models eta-contraction on de Bruijn terms and proves that contracting the
eta-expansion of a term gives the term back. It is a specification proof
about the model, not about `quotation.ml`.

## Evidence

Pinned Agda 2.8.0 accepted the 31 equations of `quotation_test.ml` between
`quoteTerm` results and expected reflected terms, covering lambdas of each
visibility, implicit and instance arguments, constructor parameters,
projections, module parameters inside and outside their module, literals,
closed and open sorts, `Setω`, irrelevant binders, and a redex. agx accepts
the same file. The owned reflection chapter now accepts
`ex04_quoted_terms`.
