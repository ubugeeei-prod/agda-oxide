# Check quantities so that erased variables never reach runtime code

The erasure lane is implementing `--erasure` quantity checking. agx
currently rejects every `@0` with "unsupported: erasure checking"
(`Parse.first_erasure` in `elab.ml`). This record states the property
the check must establish and the rules that establish it, so the
implementation can be compared against them.

## What is proved

Module `Quantities` of
[`context.agda`](../../agda-oxide/semantics/elab/scope/context.agda) models a
first-order language over natural numbers: variables, literals,
successor, a case on a natural that binds the predecessor, a let whose
binder is erased or runtime, and a type annotation. A context records
each variable's quantity. `Uses m Γ e` is the checking judgement in mode
`run-time` or `compile-time`:

- in runtime mode, only a runtime variable may be used (`here-runtime`);
- in compile-time mode, every variable may be used (`here-erased`);
- the bound value of `let @0` is checked in compile-time mode
  (`under`), so an erased binder resurrects erased variables;
- a type annotation is checked in compile-time mode.

`erase` removes the erased positions: an erased let binds zero and an
annotation loses its type.

- `sound`: for runtime code, the erased program on one environment
  computes what the source program computes on any environment that
  agrees with it on the runtime variables.
- `noninterference`: changing only erased variables does not change the
  value of runtime code.
- `leak-rejected`, `leak-value`, `leak-erased`: `let @0 x = 1 in x` is
  rejected, and erasing it would change its value from 1 to 0. The
  variable rule is therefore necessary for `erase` to be sound.
- `typed` and `resurrected`: an erased variable may appear in a type, and
  in the value of another erased binding.

## Evidence from pinned Agda

With `{-# OPTIONS --erasure #-}`, pinned Agda 2.8.0:

- rejects `f : @0 Nat → Nat; f x = x` with `VariableIsErased`;
- accepts `g : @0 Nat → Nat; g x = 0`;
- accepts `id′ : (@0 A : Set) → A → A; id′ A x = x` (A in a type);
- accepts `use n = g n` for `use : @0 Nat → Nat` (erased to erased);
- rejects `use n = h n` for `h : Nat → Nat` with `VariableIsErased`;
- accepts `let @0 m : Nat; m = suc n in n`, and rejects the same let
  returning `m` with `VariableIsErased`;
- rejects `leak = secret` for `@0 secret : Nat` with `DefinitionIsErased`,
  and accepts `secret` in the type `n ≡ secret` of a runtime function;
- rejects `k zero = 0; k (suc n) = 1` for `k : @0 Nat → Nat` with
  `SplitError.ErasedDatatype`: matching on an erased natural is a
  runtime use.

agx reports "unsupported: erasure checking" for all of them at this
commit, so none is wrongly accepted. When the erasure lane lands, these
ten programs are the conformance cases to add.

## Conformance after quantity checking landed

After [`0533_erasure`](0533_erasure.md), agx gives the same answers as
pinned Agda 2.8.0 on all ten programs. The case "should keep erased
variables out of run-time code as the model does" in
[`expression_test.ml`](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
checks them. One diagnostic differs: for the let-bound `m`, Agda reports
`VariableIsErased`, while agx reports `DefinitionIsErased`. The case
matches only the message text that the two share.

## Scope

This is a specification proof about the model. It omits functions and
application (an erased parameter is the erased let of its argument),
erased definitions (the model treats them as erased variables), types
other than ℕ, matching on erased arguments of a datatype with one
constructor or on forced indices, which Agda permits, and the `@ω` and
`@1` distinction beyond runtime use. It does not model irrelevance,
which is a different modality.
