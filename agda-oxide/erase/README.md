# Erased IR

[`Erase`](erase.mli) lowers a checked module to the untyped IR that the code
generators share. It removes types, levels, `@0` and irrelevant arguments and
proof-like values such as `_≡_` and `¬ A`, and turns each checked case tree
into a statement that tests constructors in the evaluator's order:

- a `Switch` names its datatype, scrutinizes one local and binds the retained
  fields of each constructor in order; a missing constructor and an absurd
  leaf are explicit `Unreachable`s;
- builtin naturals are their own shapes and their arithmetic, comparisons and
  division helpers are `Primitive` operations;
- `Call (f, args)` passes exactly a definition's retained parameters, and
  closures are the explicit `Lambda` and `Apply` forms; `Erase.lift` turns
  every `Lambda` into a first-order definition and a `Closure` of its
  captured locals;
- a self tail call is `Again`, so a backend can emit a loop;
- arguments are evaluated left to right.

A postulate needs a `{-# COMPILE JS #-}` binding, and anything the lowering
cannot compile is an error that names the definition. The
[JavaScript emitter](../js/README.md) is the first consumer.
[Decision 1341](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md)
records the scheme. [Erasure model](erase.agda)
