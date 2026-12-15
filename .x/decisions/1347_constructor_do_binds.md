# Desugar a do block whose bind is a constructor

The library lane found that Ag2O refused a `do` block when `_>>=_` is a
constructor, with "non-function operator in do notation"
([decision 1332](1332_typed_declarative_ui.md)). Agda 2.8.0 desugars the
block by name, so any `_>>=_` or `_>>_` in scope will do:

```agda
data M (A : Set) : Set₁ where
  ret : A → M A
  _>>=_ : ∀ {B : Set} → M B → (B → M A) → M A
twice : ∀ {A : Set} → A → M A
twice x = do
  y ← ret x
  ret y
```

## Decision

`do_step` in [`expression.ml`](../../agda-oxide/semantics/elab/expressions/expression.ml)
returns the head of the operator and its two operands. A function head is
applied as before. A constructor head is checked with `Heads.check_constructor`,
as a written constructor application is, against the expected type. When
the block is inferred, its type is a fresh metavariable. Any other head,
such as a sort, is still refused, now with "do notation whose operator is
neither a function nor a constructor".

## Evidence

[`expression_test`](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
accepts the example and an inferred block as the value of an unannotated
`let`, and rejects a block that ends in a value of the wrong type
(`A !=< M A`) and one that needs the missing `_>>_`. Pinned Agda 2.8.0
gives the same verdicts and messages. The elab and check suites and the
owned fixtures pass. On the 150-file Cubical sample and the 15 passing
files that use `--lossy-unification`, the output is identical.
