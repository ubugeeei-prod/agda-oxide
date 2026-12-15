# Check index generalization before relying on constructor injectivity

Keep the evidence for two questions separate when splitting without K.
Can the checker generalize the indices of a constructor equation? If it
can, which fields are already fixed by those indices? A successful answer
to the second question alone cannot justify decomposing the equation.

## A missing negative case

At `8a1857c4`, every [owned without-K case](../fixtures/owned/features/ch32_without_k/README.md)
agreed with pinned Agda. The ordinary injectivity example uses `suc`, whose
result type has no indices. Replacing that example with a second equality
layer exposes a different obligation.

```agda
{-# OPTIONS --safe --without-K #-}
module indexed_eta where
open import Agda.Builtin.Equality

loop : {A : Set} {x : A} (p : _≡_ {A = x ≡ x} refl refl) → p ≡ refl
loop refl = refl
```

Run `agda --no-libraries --double-check indexed_eta.agda` and
`agx check indexed_eta.agda` in the directory containing that file.
Agda 2.8.0 reports `SplitError.UnificationStuck` on the pattern. The inner
equation is `refl = refl` at type `x ≡ x`. Its index `x` cannot be generalized,
and deletion of a reflexive equation would require K. The baseline agx
accepted the definition. In [`constructor_equations`](../../agda-oxide/semantics/elab/constraints/indices.ml)
the two empty field lists contributed no equations, so this obligation
disappeared.

## Differential controls

All rows use `--safe --without-K` except the explicit K control. The
baseline agx accepted every row. Each Agda rejection below was
`SplitError.UnificationStuck`.

| Equation to decompose | Agda 2.8.0 |
| --- | --- |
| `refl = refl` at `x ≡ x` for arbitrary `x : A` | Reject |
| Same equation with `--with-K` | Accept |
| `refl = refl` at `suc n ≡ suc n` for `n : Nat` | Reject |
| `refl = refl` at `zero ≡ zero`, also with `id zero` on both sides | Accept |
| `c = c` for `data D (A : Set) (x : A) : A → Set` and `c : D A x x` | Reject |
| `c y = c z` for the same family with `c : A → D A x x` | Reject |
| `c = c` for `data D (n : Nat) : Nat → Set` and `c : D n n` instantiated at `zero` | Accept |
| `c x = c x` for `data D (A : Set) : A → Set` and `c : (x : A) → D A x` | Accept |

The nonempty-field example derives `y ≡ z` by matching the given equality
against `refl`. The others prove that the supplied proof equals `refl`.
The results rule out using constructor arity alone. Even a fixed parameter
can reduce to a closed constructor at the split.

[Linear index fields](0210_linear_constructor_indices.md) and
[nested indexed constructors](0600_omitted_cone_apex.md) describe the
field omission check. The open question is how much of generalization can
be decided at declaration time and which equations require the instantiated
index type at the split. These probes test executable behavior, leaving
proof-relevant unification and its implementation refinement open.
