# Keep the outer parameters of submodules under a public open

```agda
module Library (C : Nat) where
  module Outer (p : Nat) where
    module Inner (q : Nat) where …
  open Outer public
```

Another file can write `Library.Inner C p q`. agx cleared the parameters of every
name that a public open passes on, including those inside `Inner`, so `Inner`
seemed to take `C` and `q` only and the arguments shifted by one.

`foreign` in [`imports_scope.ml`](../../agda-oxide/semantics/elab/scope/imports_scope.ml) now
leaves a submodule's telescope alone when the module that re-exports it also
declares the opened one. The names of `Outer` itself, and submodules without a
telescope, keep the earlier rule.

This is the first of two causes that stopped
`Graded/Erasure/Consequences/Soundness/Erased-matches` of graded-type-theory.
[Decision 3869](3869_unused_datatype_parameters.md) has the second.

[Measurements](../bench/history/2026_12_25_graded_type_theory_roots/README.md).
