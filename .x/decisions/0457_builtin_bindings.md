# Bind each builtin once, and only to a definition of its shape

Until this record, agx accepted `BUILTIN` pragmas that pinned Agda 2.8.0
rejects, and two of them proved false.

- A builtin could be bound again after an import had bound it. After
  `open import Agda.Builtin.Nat`, `{-# BUILTIN NATURAL N #-}` replaced the
  kernel's numerals with N's constructors. `primCharToNat 'a'` then matched
  as `zero` of `Nat`, because the kernel picks a branch by the ordinal of
  `NATURAL`'s constructor. Rebinding `BOOL`, `TRUE`, and `FALSE` after the
  same import made the imported `_==_` return constructors of the new type,
  and a match on `Bool` again chose the branch by ordinal.
  [`rebound_natural_bottom`](../fixtures/owned/rejected/builtins/rebound_natural_bottom.agda)
  and [`rebound_bool_bottom`](../fixtures/owned/rejected/builtins/rebound_bool_bottom.agda)
  are the two proofs of `⊥`. Agda rejects both with
  `DuplicateBuiltinBinding`.
- `EQUALITY` needed only one constructor and one index. `Always`, whose
  constructor relates every pair, was accepted. `rewrite` then assumed four
  arguments and stopped with "internal error: equality arguments".
- `LIST`, `MAYBE`, `UNIT`, and `SIGMA` were bound to any datatype, `BOOL` and
  `NATURAL` in any universe, and `LIST` with one constructor.

## Decision

[`Pragmas.bind_builtin`](../../agda-oxide/semantics/elab/declarations/pragmas.ml)
follows `Agda.TypeChecking.Rules.Builtin` and `bindBuiltinName`:

- A builtin is bound at most once among the module and everything that its
  imports bring. `Interface.bound` answers from the module's own view, so
  modules that are checked in the same session but do not import each other
  stay independent, as in Agda. `Interface.conflict` walks what an import
  would bring and finds a builtin or literal converter bound differently,
  which Agda's `mergeInterface` rejects. The import is then refused, so
  binding locally and importing later is rejected too.
- `NATURAL` and `BOOL` need a datatype in `Set` without parameters or indices,
  with exactly two constructors of the expected types. Agda orders the
  constructors by their numbers of fields before giving them roles, and so
  does agx, so `suc` may come first.
- `LIST` and `MAYBE` need two constructors, ordered the same way. agx admits
  the two shapes that Agda's check against `Set → Set` accepts in practice:
  `D {a} (A : Set a) : Set a`, as in `Agda.Builtin`, and `D (A : Set) : Set`.
  The string primitives still require the level-polymorphic shape.
- `UNIT` needs a record in `Set` with no fields. `SIGMA` needs a record with
  two fields of type `{a b} (A : Set a) (B : A → Set b) → Set (a ⊔ b)`.
  `primStringUncons` still checks the pair constructor.
- `EQUALITY` follows `bindBuiltinEquality`. The last two binders of the type
  have the type of the third-last. The single constructor takes at most one
  argument, of the last parameter's type, and relates the last variable to
  itself. This accepts `_≡_ {A : Set}` as Agda does.
- `CHAR`, `STRING`, and `WORD64` still need agx's primitive type. A
  postulate, which Agda accepts, is refused as unsupported. Other
  definitions are errors, as in Agda.
- Every check runs before the binding, and an arithmetic function is marked
  as a builtin only after its binding succeeds.

Rewriting, `with … in`, and the primitives that state equations build
`_≡_ {a} {A} x y` and match on `refl`. They call
`Session.standard_equality`, which accepts only the shape of
`Agda.Builtin.Equality`. For any other `EQUALITY` they report an unsupported
feature. The internal error is no longer reachable: the binding check
rejects `Always`, and rewriting rejects every shape it cannot build.

The specification section "Each builtin is bound once" in
[`pragmas.agda`](../../agda-oxide/semantics/elab/declarations/pragmas.agda) models the
bindings as a list. It proves that binding a bound builtin is refused, and
that a successful binding never changes what an earlier binding answers.
This is a specification proof about the model, not a proof about
`pragmas.ml`. The executable evidence is the unit tests in `pragmas_test.ml`
and `interface_test.ml` and the owned fixtures.

## Evidence

Pinned Agda 2.8.0 rejected each of the 15 modules in
[`owned/rejected/builtins`](../fixtures/owned/rejected/builtins) with the
error that its header names. agx rejects all 15. Agda and agx accept
[`builtin_modules`](../fixtures/owned/builtin_modules.agda), which imports
the builtin modules through overlapping paths and computes with them, and
[`own_natural`](../fixtures/owned/own_natural.agda), which binds a
user-defined `NATURAL` with its successor first, and a level-free
`EQUALITY`.

## Open questions

- Resolved by [decision 0493](0493_builtins_once_per_session.md). The
  kernel's numeral and boolean bindings are session-wide, and so are Agda's:
  a module sees the builtins of the modules checked before it in the
  session. agx now refuses a second binding in a session, as Agda does, so
  the kernel is never rebound.
- `ZERO`, `SUC`, `NIL`, `CONS`, and `REFL`, which Agda accepts with a
  deprecation warning, are refused as unsupported, as before. So are
  `FLOAT`, the reflection builtins, `REWRITE`, sized types, and the cubical
  builtins.
- `INTEGERPOS` and `INTEGERNEGSUC` must still be different constructors,
  which Agda does not require. `INTEGER` still requires both constructors
  to take a natural number.
- A redeclared `primitive` is not yet checked against Agda's
  `DuplicatePrimitiveBinding`. The kernel gives each primitive a fixed
  meaning, so the redeclaration cannot change what it computes.
