# Require clauses below an ordinary with

A differential mutation run over the self-checked specifications deleted
the only continuation of
`unique zero (suc s) i j p with disjoint i (address s j) p` in
`agda-oxide/jit/eval/rules.agda`. Agda 2.8.0 rejects the mutant with
`[Syntax.MissingWithClauses] Missing with-clauses for function unique`,
and ag2o accepted it.

ag2o reached the with-function with no clauses and left coverage to
decide. The abstracted value has type `⊥`, so coverage found no case to
cover. With an inhabited type the same input was rejected as incomplete
pattern matching. The smallest accepted program was:

```agda
data ⊥ : Set where
elim : {A : Set} → ⊥ → A
elim x with x
```

Agda's scope checker requires at least one clause below a clause with an
ordinary `with`, whatever the type. `Patterns.build_nodes` now fails with
Agda's message when it groups no children under such a clause. Inline
`with p ← e` clauses have no children by design and are unaffected.

## Verification

* The auxiliary tests now expect the Agda message for `f n with n`. They
  add the empty-type case above.
* Upstream `Fail/MissingWithClauses` and `Fail/BothWithAndRHS` report
  Agda's error instead of a coverage error.
* No verdict changed among the 508 upstream `Succeed` and `Fail` files
  that use `with`, comparing builds before and after the change.
