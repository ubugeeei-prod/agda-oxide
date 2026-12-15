# Check operands before a blocked result type

The playground lanes found that Ag2O rejected `use (ev k)` with
`{n₁ : Nat} → n₁ ≡ n₁ → Nat !=< n ≡ n → Nat`
([decision 1296](1296_playground_examples.md), difference 3), where Agda
2.8.0 accepts it:

```agda
Sem : Ty → Set
Sem nat = Nat
Sem fun = ∀ {n : Nat} → n ≡ n → Nat
ev : ∀ {t} → Code t → Sem t
use : Sem fun → Nat
test : Code fun → Nat
test k = use (ev k)
```

Both checkers insert the hidden lambda `λ {n} → ev k` for the expected
`Sem fun`. The application planner then compared the result type
`Sem ?t` with `n ≡ n → Nat` before it checked `k`. The comparison
solved `?t := fun` by inverting `Sem`, so the result became
`{n₁ : Nat} → …`, too late for the hidden argument to be inserted.

Agda's `checkArgumentsE` compares the target type before the arguments
only when `isRigid` holds. A call of a function with clauses is not
rigid. After the arguments, `ExpandLast` inserts the trailing hidden
arguments of the reduced type.

## Decision

The planner in [`Heads.check_application`](../../agda-oxide/semantics/elab/expressions/heads.ml)
no longer compares a result early when the result is a call blocked on a
metavariable and some operands are still waiting. It checks those operands
first, then inserts the hidden arguments exposed by the reduced type and
compares the result. A rigid result is still compared first, as before.

Two cases keep the early comparison. One is a planner that holds a
constrained placeholder, since those operands wait for the comparison.
The other is a waiting operand whose own type is blocked or unknown.
Agda postpones such an operand until its type is known. Ag2O cannot
postpone it, and the comparison is what fixes that type. An example is
the lambda in `CubeRelConst₀₁→Path (λ i → …)` in
`Cubical/Foundations/Cubes/Subtypes.agda`, whose domain is the blocked
`CubeRelConst₀₁ ?n …`. The first version of this change checked that
lambda first and was rejected by the owned conformance fixtures.

## Evidence

[`heads_test`](../../agda-oxide/semantics/elab/expressions/heads_test.ml) accepts
the example and rejects two variants that Agda 2.8.0 also rejects:
`Code nat` (`Nat !=< n ≡ n → Nat`, now the same message as Agda's) and
`use : (Nat → Nat) → Nat`. The elab, core and check suites and the owned
fixtures pass. On 150 Cubical f92da774 files that pass on `main`, the
first output line is identical before and after.
