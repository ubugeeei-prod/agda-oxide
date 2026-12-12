# Isolate the cost of projecting a Woset equivalence

At 8afeb129 the first 308 lines of Cubical.Relation.Binary.Order.Woset.Simulation
check with 91 definitions. Through line 397 the same root exhausts the
default 100 million steps. Both prefixes used the original library flags
and a matching short module name. Temporary instrumentation near exhaustion
at 30 million and 100 million steps found the last global `inv` and
origin token 5357 in line 327, `pres≺ = IsWosetEquiv.pres≺ (snd weq)`.
The following smaller example removes the outer selector, the initial
segment construction and the embedding proof.

```agda
module Second where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Relation.Binary.Order.Woset.Base

probe : {ℓ ℓ' : Level} (A B : Woset ℓ ℓ') → A ≡ B → Woset ℓ ℓ'
probe A B p = A
  where weq = invEq (WosetPath A B) p
        second = snd weq
```

Omitting the last binding checks two definitions. Replacing it with
`first = fst weq` checks three. Both `snd weq` and `weq .snd` exhaust
the budget. Agda 2.8.0 accepts the first and second projection examples
under the Cubical library flags. A separate run with `--double-check`
on the variant with the outer selector stopped in Foundations.Prelude
at 588:39 with ShouldBePath, before reaching the example.

The instrumented stack runs from Expression.apply_with_instances at
expression.ml line 1862 through evaluation to Eval.transport at eval.ml
line 1766 and Eval.rigid_bound. A single traversal close to exhaustion
had only visited 2,155 values, with 1,162 identity hits. The
[profile and cache trial](../bench/history/2026_12_13_woset_projection/README.md)
show why extending the cache from [0904](0904_applied_field_transport.md)
alone is insufficient. Keep the current evaluator and resource limits.
Next isolate which argument values the dependent projection type needs,
and measure repeated transport evaluation before considering any reuse.
Any reused bound must stay sound under metavariable assignment and
changes to active rewrite rules.
