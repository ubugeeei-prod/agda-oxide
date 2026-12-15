# Bind each builtin once in a session, as Agda does

[Decision 0457](0457_builtin_bindings.md) bound each builtin at most once
among a module and its imports. It left this open: the kernel folds natural
literals and the boolean results of primitives by one binding for the whole
session. A module that binds `NATURAL` itself could change that binding.
Then a later module whose import of `Agda.Builtin.Nat` was already loaded
would be checked with the first module's numerals. 0457 proposed that the
kernel rebind from the module's own view when it enters each module.

## What pinned Agda does

Pinned Agda 2.8.0 does not check the modules of one session separately. Its
type-checking state keeps the builtins of every module that it has checked,
and a module checked later sees them even if it does not import them. With
no interface files:

- [`sibling_builtins`](../fixtures/owned/sibling_builtins.agda) imports
  `own_nat`, which binds `NATURAL` to its own `N`. It then imports `numeral`,
  which has no imports and defines `three = 3`. Agda accepts it, and
  `numeral.three` is an `N`. Checked alone, `numeral` is rejected with
  `NoBindingForBuiltin`.
- [`sibling_bound_before`](../fixtures/owned/rejected/builtins/sibling_bound_before.agda)
  imports `uses_nat`, which imports `Agda.Builtin.Nat`, and then `own_nat`.
  Agda reports `DuplicateBuiltinBinding` at the `BUILTIN NATURAL` pragma of
  `own_nat`, though `own_nat` does not import `Agda.Builtin.Nat`.
- [`sibling_bound_after`](../fixtures/owned/rejected/builtins/sibling_bound_after.agda)
  imports the same modules in the other order. Agda reports the duplicate at
  the `open import Agda.Builtin.Nat` of `uses_nat`. `Agda.Builtin.Nat` comes
  precompiled with Agda, so its binding meets the session's binding when the
  interface is loaded, at the import.
- A second `FROMNAT` in a sibling is refused the same way.

Literals scoped strictly to the module's view would reject
`sibling_builtins`, which Agda accepts. That would be a new parity deviation,
not a soundness fix.

## Decision

agx keeps Agda's session semantics and closes the gap the other way: a
session never holds two bindings of a builtin.

- `Pragmas.bind_builtin` refuses a binding when the module's own view binds
  the builtin, as before. It also refuses one when the session bound the
  builtin in a module checked earlier (`Session.builtin`). The same rule
  covers `FROMNAT`, `FROMNEG`, and `FROMSTRING`.
- A module of Agda's own library (`Agda.Builtin.*`) that would bind such a
  builtin raises `Session.Duplicate_builtin`. The nearest importing module
  outside the library reports "duplicate binding for builtin B through the
  import of M" at its import, which is where Agda reports it.
- `Interface.conflict` still refuses an import that brings a different
  binding than the module's view has. Under the rule above, every module of
  a session is checked against the session's bindings first, so this check
  should no longer fire. It stays as a guard on imports.

The kernel's `nat_zero`, `nat_suc`, `bool_true`, and `bool_false` are set
only by a successful binding. Each is set at most once per session, so
every module in it folds literals and boolean results by the single
binding that elaboration resolves them to. Each root that `agx check`
checks, each parallel worker, each restored import image, and each LSP or
workspace document starts its own session, or a copy of a session whose
modules all belong to the root's imports. No binding crosses those
sessions.

The evaluator and its hot paths are unchanged.

[Decision 0483](0483_literal_views.md) specifies the rule in the model
`LiteralViews` of
[`interface.agda`](../../agda-oxide/semantics/elab/scope/interface.agda): an
admitted session binds each builtin at most once, and its view answers
every module's own and imported bindings. That is a specification proof
about the model, not a proof about `pragmas.ml`. The executable evidence
is listed below.

## Evidence

- Pinned Agda 2.8.0 accepts `sibling_builtins`. It rejects
  `sibling_bound_before` and `sibling_bound_after` with
  `DuplicateBuiltinBinding`, in `siblings/own_nat.agda` line 8 and in
  `siblings/uses_nat.agda` line 4. agx gives the same verdicts at the same
  lines (`.x/fixtures/.snap/rejected_builtins.snap`). The helpers live in
  subdirectories, which the rejected-fixture runners do not enumerate.
- `pragmas_test.ml` covers both orders of sibling bindings, a sibling
  `FROMNAT`, and a numeral in a module without `NATURAL`, both after and
  before the binding module. `check_test.ml` checks the fixtures in process.
- `cli_test.ml` checks six roots in one `agx check` invocation, with
  `--jobs 1` (the serial import image) and `--jobs 4` (the concurrent image).
  The roots alternate between binding `NATURAL` themselves (successor
  first) and importing `Agda.Builtin.Nat`. Each proves `pred 3 ≡ 2`, which a
  numeral folded by the other binding would turn into `zero`.
  `workspace_test.ml` does the same with two open documents, rechecked in
  the other order after a change.

## Remaining differences

- agx reports the column of `import` where Agda reports the module name
  inside the import. The line is the same.
- Elaboration still resolves `FROMNAT`, `FROMNEG`, and `FROMSTRING` from
  the module's own view. A sibling's literal converter is not applied to a
  module that does not import it, though Agda would apply it. That module
  then needs the converter itself, so agx rejects such programs and never
  accepts one that Agda rejects.
- With interface files, the outcome in Agda depends on which modules are
  loaded from `.agdai` and which are checked from source. agx always checks
  from source within a session, as Agda does without interface files.
