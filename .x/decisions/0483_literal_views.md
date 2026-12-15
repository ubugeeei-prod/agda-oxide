# Builtin bindings agree within a view and across a session

A builtin binding, such as `NATURAL`, or a literal converter, such as
`FROMNAT`, decides what a literal means. The kernel folds literals by the
session's bindings (`Interface.agree`). That is sound only if no module's
literal is read under a binding other than the one its check resolved.

## What Agda does

Pinned Agda 2.8.0, checking without interface files, carries the builtin
bindings of every module that a session has checked into the next module,
even one that does not import it. With `OwnNat` binding `NATURAL` to its
own `N`, a root that imports `OwnNat` and then `Numeral` is refused with
`DuplicateBuiltinBinding` at `Numeral`'s `open import Agda.Builtin.Nat`.
In the reverse order the error is reported at `OwnNat`'s pragma. A later
sibling can also write literals that only an earlier sibling's binding
makes legal. So a session binds each builtin at most once, and the literal
lane follows this rule instead of scoping literals to each module.

## Correction

The first version of this record claimed that Agda lets two modules in one
session, neither importing the other, bind the same builtin differently.
It also asked that literals resolve only in each module's own view. Both
claims are false for pinned Agda, as the literal lane showed, and the
repro above confirms it. The proofs about a single view still hold. The
record and the model now also cover the session.

## Model

Module `LiteralViews` of
[`interface.agda`](../../agda-oxide/semantics/elab/scope/interface.agda) numbers
builtins and definitions. It models an interface as the events its check
recorded: a binding, or an imported interface with its own events. `bring`
applies events to a view, newest first, as `Interface.apply` does. `admit`
refuses a binding when the view already binds the builtin, as
`bind_builtin` does. It refuses an import when `conflicts` finds one of the
import's bindings bound otherwise in the view, as `Interface.conflict`
does. `admit-all` admits a session's modules in order, each from the view
the earlier ones left. The model proves:

- `admit-view`: an admitted module's view is its starting view with its
  own events brought in front.
- `admit-agree`: if every imported interface was itself admitted, an
  admitted view binds each builtin to at most one definition.
- `imports-agree`: every builtin that an imported module resolved, the
  importing module resolves to the same definition.
- `session-agree` and `session-resolves`: an admitted session's view binds
  each builtin at most once. It also answers every module's own bindings
  and those its imports bring. Folding literals by the session's view
  therefore reads each literal under the binding its module's check
  resolved.
- Evaluated examples: two modules that bind builtin 0 to 1 and to 2 are
  each admitted alone. Combining their separately admitted views answers 2
  in the module that bound 1, which is why such views must not be merged.
  A session refuses the second of the two in either order, and a module
  importing both is refused.

The model omits the `brought` set that skips an interface met twice, the
reuse flag (covered by the reuse section of the same file), instances,
and the kernel's folding of literals. Builtins and literal converters are
both numbered builtins. This is a specification proof about the model,
not a proof about `interface.ml`, `session.ml`, or the kernel.

## Conformance tests

The session rule landed in `f4091465`
([0493](0493_builtins_once_per_session.md)). The `pragmas_test.ml` case
"should bind each builtin once among the modules a session checks",
written by the literal lane, covers the evaluated examples:
siblings that bind `NATURAL` or `FROMNAT` twice are refused in either
order, and a numeral in a module that binds nothing reads the session's
binding. The case "should read numerals through an import as the literal
view model" adds `imports-agree` and `session-resolves`. A numeral in an
importing module and one in the root both mean the constructors of the
module that bound `NATURAL`, so `Importer.two ≡ suc (suc zero)` and
`4 ≡ suc (suc Importer.two)` hold by `refl`. Pinned Agda 2.8.0 accepts
the same root. These are conformance tests on a few sessions, not
refinement proofs.
