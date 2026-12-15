# Abstract and opaque definitions are constants outside their scope

An `abstract` definition unfolds only inside the abstract block that
defines it. An `opaque` definition unfolds only where an `unfolding` clause
names it. Everywhere else, conversion must treat the definition as a
constant. Otherwise a check outside the scope could depend on a body that
the scope is free to change. At this commit `declarations.ml` refuses both
blocks as unsupported, and a lane is adding them. This record states the
rule the implementation must meet.

Module `SealedDefinitions` of
[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) models numerals,
addition, and references to numbered definitions. A definition is either
transparent or sealed in a scope. The module takes a parameter
`sees : Loc → Scope → Bool`. For `abstract` it is the enclosing-block
test, and for `opaque` it is the `unfolding` set. Evaluation unfolds a
sealed definition only when the location of the check sees its scope;
otherwise the definition evaluates to a constant. Unfolding a transparent
definition keeps the location of the check, as Agda keeps the abstract
mode of its environment. The module proves:

- `hidden-irrelevant`: two signatures that differ only in bodies hidden
  from a location evaluate every term alike there.
- `convertible-same`: so conversion at that location gives the same answer
  under either signature. No check outside a scope depends on a sealed
  body.
- `sealed-constant` and `sealed-unfolds`: outside its scope a sealed
  definition is its constant, and inside it is its body.

`SealedExamples` evaluates one scope. A sealed `d = zero` is not
convertible with zero outside the scope, but is inside it. A transparent
definition `suc d` keeps `d` sealed when it unfolds outside, and `d + 1`
stays stuck on the constant.

The model omits types, metavariables, pattern matching, and how a location
is computed from modules and blocks. It also omits Agda's rules about
which abstract names a type signature may expose. This is a
specification proof about the model, not a proof about `eval.ml` or
`unify.ml`. Once the blocks are supported, a conformance test should
check the two evaluated cases through `agx check`.

## Conformance test

Abstract and opaque blocks landed in `a7314656`
([0486](0486_abstract_and_opaque_definitions.md)). The `declarations_test.ml`
case "should give the same answers outside a seal for every sealed body"
runs the evaluated examples through the checker with the sealed body
`d = 0` and again with `d = 5`. With either body, `d + 1 ≡ suc d` holds by
`refl` inside the block and not outside it. Outside, `e = suc d` is
`suc d` but not `suc 0` or `suc 5`. Pinned Agda 2.8.0 gives the same
answers. This is a conformance test on two bodies, not a refinement proof
of `hidden-irrelevant`.
