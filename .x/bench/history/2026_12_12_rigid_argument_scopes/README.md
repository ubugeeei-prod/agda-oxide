# Scope restriction under a function variable

Compare `938314be` with [decision 0860](../../../decisions/0860_rigid_argument_scopes.md)
on Darwin arm64 with OxCaml 5.4.0+ox in the Dune development profile.
In module bias_bench open the builtin Nat module renaming Nat to ℕ,
Bool and Equality. Repeat the definition t0 through t31. Agda 2.8.0
accepted the control. Its last operand gives a direct equation that
lets both builds infer the operation.

```agda
module _ (f : ℕ → ℕ → ℕ)
         (cong : ∀ x y {z} → x ≡ y → f x z ≡ f y z)
         (use : {g : ℕ → ℕ → ℕ} → (∀ x y z → x ≡ y → g x z ≡ g y z) →
                (∀ x y → g x y ≡ f x y) → ℕ) where
  t0 : ℕ
  t0 = use (λ x y z p → cong x y p) (λ x y → refl)
```

Run fresh `agx check --jobs 1` processes with 16 copies of the path.
Both builds checked 32 definitions per copy. Alternate order, discard
one warm-up pair and collect nine pairs with `/usr/bin/time -lp`.
Median wall and user times stayed at 0.04 s and 0.02 s. Median peak RSS
changed from 20,676,608 to 20,627,456 bytes and retired instructions
increased from 384,506,647 to 389,344,876 (+1.26%). Other jobs ran
concurrently. [Raw pairs](samples.csv)

## Intersecting variable spines

Compare `3dab85af` with its intersection change using two copies of the
former revision's `unify.agda` in each invocation and otherwise the same
protocol. Both builds accepted all 840 definitions per copy, including
the prior family inference cases. Median wall and user times stayed
at 0.10 s and 0.09 s. Median peak RSS grew from 28,917,760 to 28,934,144
bytes and median retired instructions changed from 787,908,036 to
787,880,907. [Raw pairs](intersection.csv)
