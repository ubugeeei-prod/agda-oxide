# A tactic's solution is checked like any term

[Decision 0541](0541_run_metaprograms.md) runs `unquote tactic` against a
type by running the tactic on a new hole. A tactic proposes a solution as
reflected syntax, and Agda does not trust it: the syntax is elaborated
against the hole's type like a term written in the source. This record
states that property for agx's interpreter and proves it for a model, so
that `--safe` reasoning about tactics, including tactic arguments, can rest
on the elaborator alone.

## Rule

- A tactic fills its hole only through `unify`. In
  [`metaprograms.ml`](../../agda-oxide/semantics/elab/reflection/metaprograms.ml),
  `unify` unquotes both sides with `unreflect`, which elaborates them
  against one fresh type. The hole's side unifies that type with the hole's
  type. `Core.equate` then solves the hole with the elaborated term, and
  never with the reflected syntax.
- The elaborator may defer part of a check as obligations. The declaration
  is accepted only after they are discharged. `catchTC` restores the
  obligations along with the solutions when its computation fails.
- A hole that the tactic leaves empty is an unsolved metavariable, which is
  never accepted.

## Specification

[`metaprograms.agda`](../../agda-oxide/semantics/elab/reflection/metaprograms.agda),
module `Tactics`, is parameterized by terms, types, reflected syntax, a
typing judgement, and an elaborator `check s A` that returns a term and its
deferred obligations. A tactic is built from `return`, `bind`, a failure,
`catch`, and `unify` of two sides, each the hole or reflected syntax. A
state is the hole's contents and the pending obligations.

Under the hypothesis that `check` is sound (its term has the type it was
checked against once its obligations hold):

- `fill-sound` and `step-sound`: filling the hole, comparing it with a
  second solution, and unifying two other terms keep the state sound. A
  sound state is one where the hole's term has the hole's type once the
  pending obligations hold.
- `perform-sound`: every run keeps the state sound. A failed computation
  under `catch` hands its handler the state from before it.
- `unquote-sound`: if the tactic, started on an empty hole, leaves a term
  `t` and obligations `os`, then `t` has the hole's type once `os` hold.

This is a specification proof about a model, not a refinement proof of
`metaprograms.ml`. It assumes the soundness of the elaborator, which is not
proved here. It also assumes that a hole does not occur inside the syntax
on the other side of `unify`. agx unquotes a reflected metavariable only as
the tactic's own hole, and rejects a solution that contains it: for
`unify hole (con (quote suc) (… hole …))` agx reports `_197 != suc _197`,
and pinned Agda 2.8.0 also rejects the module, with the metavariable
unsolved. The model omits other effects: unifying two terms other than the
hole is opaque, and fresh metavariables created during elaboration are left
to the elaborator.

Tactic arguments (`@(tactic t)` on a hidden binder) are being added in
another lane. Agda's `implicitNamedArgs` and `unquoteTactic` run the same
`unquote` against the argument's type. Once agx does the same,
`unquote-sound` applies to them without change. This record does not claim
it before that code lands.
