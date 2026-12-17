# Recover a constant path from its literal point

In Cubical.Algebra.GradedRing.DirectSumFun, the proof of transport
along a loop at zero compares a family under transport with a constant
family. The smaller example has the following shape.

```agda
test : (G : ℕ → Type) (x : G 0) (p : 0 ≡ 0) → subst G p x ≡ x
test G x p = cong (λ X → subst G X x) (isSetℕ _ _ _ _) ∙ transportRefl _
```

The second path argument to isSetℕ is inferred. Comparing the two
families gives a blocked application of this path to a fresh interval
variable against the literal 0. Giving the constant path explicitly
worked. Conversion tried the whole path for a point constructor but
left literal points blocked.

Use the existing whole-path trial for literals in either orientation.
Keep the assignment mode, pattern restriction, both endpoint checks
and rollback. The native test checks that conversion without solving
leaves the meta untouched and that changing either endpoint prevents
assignment. The [Agda model](../../agda-oxide/semantics/core/unify/unify_conversion.agda)
proves the boundary condition on a two-face model of a natural line.
It does not verify the solver implementation.

Agda 2.8.0 and all four evaluator modes agree on ten small inputs,
including a large natural, a character, a string and two negative
controls. The original module now reaches the resource limit and is
still outside the verified set. Keep the default budget.
[Measurements](../bench/history/2026_12_17_literal_lines/README.md)
include the isolated resource boundary and two unchanged roots.
