# Sealed definitions stay sealed for importers

[Decision 0486](0486_abstract_and_opaque_definitions.md) seals abstract and
opaque definitions by withholding their bodies, and discloses them when the
scope changes. [Decision 0485](0485_sealed_definitions.md) proves that
conversion outside a scope never depends on a body hidden there. Neither
says what an importer sees of a module that the session checked earlier, or
restored from a checked-import image, perhaps after another module unfolded
its opaque definitions. This record specifies that, and records a
divergence found while testing it.

## Rule

An importer sees an imported sealed body only where its own scope does:

- An opaque definition: inside an opaque block of the importer that unfolds
  the definition's block, directly or through `unfolding` clauses.
- An abstract definition: inside an abstract block of the definition's
  module or of a submodule declared in the same file. Agda's
  `treatAbstractly'` compares module names with `isLeChildModuleOf`, and
  names compare by identity. A separately checked top-level module whose
  dotted name extends the owner's (`Sealed.Child` for `Sealed`) is not a
  submodule.

What earlier modules of the session disclosed has no effect.

## Specification

[`session.agda`](../../agda-oxide/semantics/elab/scope/session.agda):

- `Disclosure` models `Session.reveal` as `conceal` followed by
  `disclose` on a shown-or-withheld state for each seal. `reveal-exact`
  proves that afterwards a seal is shown exactly when the current scope
  sees it, for any prior state. `history-free` restates it: the result
  depends on the scope alone. So whatever another module disclosed, and in
  whatever state an import arrives, the importer's first scope change
  reseals what it may not see. The guard that skips disclosing in a concrete
  scope is covered, as there the scope sees nothing.
- `AbstractScope` states Agda's rule as a unit identity plus a module path,
  and agx's `within` as a prefix test on dotted names. `importer-sealed`:
  a module of another unit never sees an abstract body. `same-unit`: within
  one unit the two rules agree. `child-by-text` and `child-sealed`: for
  `Sealed` and a separate `Sealed.Child`, agx's text test sees the body and
  Agda's rule does not.

These are specification proofs about models of the rule and of `reveal`,
not refinement proofs of `session.ml`. The model assumes that the session's
shown list mirrors each global's `sealed` flag, and that a restored image
enters the session through the same seal table.

## Conformance

`.x/fixtures/owned/rejected/sealing/` holds ten modules that pinned Agda
2.8.0 rejects with the error each header names, and agx rejects them all
(`.snap/rejected_sealing.snap`). Helpers under `seals/` declare `secret`
(abstract), `hidden` (opaque), the abstract datatype `Box`, and an importer
that unfolds `hidden`.

- `body_of_secret`, `body_of_hidden`: an importer proves an equation by
  `refl` through a sealed body.
- `unfolded_elsewhere`: the same for `hidden` after importing a module that
  unfolded it.
- `peer_peeks`: an abstract block of another module.
- `foreign_block`: an opaque block of the importer that does not unfold
  `hidden`, though it is the importer's first block as `hidden`'s is its
  module's.
- `unfolded_instances`: two instances, of `T 2` and of `T hidden`, are
  ambiguous for `T 2` inside a block that unfolds `hidden`.
- `hidden_box`, `sealed_split`: the constructor of an imported abstract
  datatype, as a term and as a pattern.
- `sealed_bottom`: refuting `hidden ≡ 2` with an absurd pattern while an
  unfolding block proves it. agx treats a sealed blocker as rigid in
  conversion, so this checks that the unifier does not treat it as a
  constructor clash. agx reports it stuck, as Agda does.
- `sealed_injective`: inverting a sealed constant function, which an
  unfolding block shows is not injective. agx reports it stuck, as Agda does.

`cli_test.ml`, case "should keep imported opaque definitions sealed in every
root", checks four roots in one `agx check`, with `--jobs 1` and `--jobs 4`.
Each unfolds `hidden` in its own block and then, outside it, resolves an
instance of `T 2` that only a sealed `hidden` leaves unambiguous. Pinned
Agda 2.8.0 accepts such a root. `Sealed` is padded, as in the builtins test of
decision 0493, so that its check spends enough kernel steps for an image to
be captured, and later roots restore it from that image. So a disclosure
that survived a block, a root, or an image would make the search
ambiguous.

Probes outside the suite also gave the same verdicts for an abstract variant
of `sealed_bottom`, an indexed datatype at a sealed index, and `agx check
--jobs 1` and `--jobs 4` over one root that unfolds `hidden` and one that
must not.

## Divergence

agx accepts `Sealed/Child.agda`:

```agda
module Sealed.Child where
open import Agda.Builtin.Equality
open import Sealed

abstract
  peek : secret ≡ 1
  peek = refl
```

Pinned Agda 2.8.0 rejects it with `[UnequalTerms] secret != 1`. agx's
`within` in `session.ml` compares the owner's qualifier as a text prefix, so
`Sealed.Child` counts as inside `Sealed`. The fixture is not in the suite,
because agx would fail it. It was reported for a fix: record the owner's
top-level module in `Abstract_in` and disclose it only in the same one. Once
fixed, the module belongs in the sealing category. The leaked equation holds,
so this is a wrong acceptance, not an inconsistency.
