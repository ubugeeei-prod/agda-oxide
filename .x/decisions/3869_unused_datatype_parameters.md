# Count a datatype parameter as used only when a constructor mentions it

Conversion skips the arguments that a function never uses, as in Agda's
`computePolarity`. A function that passes its argument to a datatype used to count
as using it. Agda asks one step further: an argument of a datatype is unused when
no field and no index of any constructor mentions that parameter.

```agda
data Reach (C : Nat) : Nat → Nat → Set where
  stop : ∀ {n} → Reach C n n

Family : Nat → Bool → Nat → Nat → Set
Family C true  m n = m ≡ n
Family C false m n = Reach C m n
```

`Family 1 c m n` and `Family 2 c m n` are therefore equal, while `Reach 1 m n` and
`Reach 2 m n` stay different. Agda has no phantom types for a datatype's own
applications. `Graded/Erasure/Consequences/Soundness/Erased-matches` of
graded-type-theory needs this for the configuration that its target language
ignores.

[`unify_family_parameters.ml`](../../agda-oxide/semantics/core/unify/unify_family_parameters.ml)
reads the constructor types of completed datatypes. A field of the same datatype
that passes the parameter on in its own position does not use it. The analysis
asks only when the arguments would otherwise add a use. One question reads each
datatype at most once and goes at most 16 datatypes deep. Where it stops, every
parameter counts as used. Results stay in a table of 64 entries per evaluation
scope. Arguments of other functions inside constructor types all count, which is
stricter than Agda.

[Measurements](../bench/history/2026_12_25_graded_type_theory_roots/README.md).
