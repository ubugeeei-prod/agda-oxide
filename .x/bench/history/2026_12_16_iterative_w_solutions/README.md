# A metavariable solved by an ordered-pair proof

Cubical `f92da774`'s `Data.IterativeSets.W` exhausts the default step
budget in `graphV⁰-inj` (lines 34–51). Agda 2.8.0 checks the module.
Bisecting a prefix copy narrows the cost to a single metavariable
solution, with or without `--lossy-unification`. Main at `4c19ad8f4`
was used, with one job and compact diagnostics, from the Cubical root
with `--include .` and the prefix directory.

Copy lines 1–33 of `W.agda` (through `graphV⁰`), rename the module and
append one of these definitions inside the `private` block:

```agda
  -- wm1: exhausts the budget after 8.6 s of user time
  test : (z : V⁰ {ℓ}) (h : El⁰ z → V⁰ {ℓ}) (b b' : El⁰ z)
         (p : ⟨ elements z b , h b ⟩⁰ ≡ ⟨ elements z b' , h b' ⟩⁰)
       → Σ (elements z b ≡ elements z b')
           (λ q → q ≡ orderedPair⁰≡orderedPair⁰ {x = elements z b} {y = h b}
                        {a = elements z b'} {b = h b'} .fst p .fst)
  test = λ z h b b' p → _ , refl

  -- wm2: the same projection checked against its type, 1.4 s
  test : (z : V⁰ {ℓ}) (h : El⁰ z → V⁰ {ℓ}) (b b' : El⁰ z)
         (p : ⟨ elements z b , h b ⟩⁰ ≡ ⟨ elements z b' , h b' ⟩⁰)
       → elements z b ≡ elements z b'
  test = λ z h b b' p → orderedPair⁰≡orderedPair⁰ {x = elements z b}
                          {y = h b} {a = elements z b'} {b = h b'} .fst p .fst
```

Agda 2.8.0 accepts `wm1`. The prefix alone checks in 1.5 s. Further
probes, each a one-line body over the same prefix:

| Body | Result |
| --- | --- |
| `refl : graphV⁰ z h ≡ graphV⁰ z h` | budget exhausted |
| `idp {x = graphV⁰ z h} refl` with `idp : x ≡ y → x ≡ y` | budget exhausted |
| `subst {x = graphV⁰ z h} {y = graphV⁰ z' h'} B p m` | checks, 1.6 s |
| the same `subst` with either endpoint inferred | budget exhausted |
| `idp {x = fromEmb (A , f , injEmbedding isSetV⁰ inj)} refl`, all variables | checks |
| `idp {x = fromEmb (El⁰ z , (λ b → ⟨ elements z b , h b ⟩⁰) , e)} refl` | checks |
| `idp {x = ⟨ z , z ⟩⁰} refl` | checks |

The cost appears only when a metavariable is solved by a value that
contains `orderedPair⁰≡orderedPair⁰ … .fst p .fst`, the injectivity
proof inside `graphV⁰`. The solution is read back from the evaluated
value (`Eval_readback.quote_full_solution`), which unfolds the composed
equivalences of `OrderedPair.agda` into normal form. Agda assigns the
unreduced term. `VCall` keeps calls only outside `Unique` inference,
and readback forces it, so projections of a retained call are not
kept either. Can a solution keep the projection of a retained call
instead of its normal form?
