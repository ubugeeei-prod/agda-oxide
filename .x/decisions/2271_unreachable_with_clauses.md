# Check unreachable with-clauses under their own patterns

[`0651`](0651_check_unreachable_clause_bodies.md) checks an unreachable
ordinary clause under its own patterns and reports Agda's
`UnreachableClauses` warning. The with-functions that `Abstraction`
generates did not run this check, so an unreachable continuation such as
the second `... | true` below was refused as unchecked:

```agda
f : Nat → Bool → Nat
f n b with b
... | true = n
... | true = zero
... | false = suc n
```

Agda 2.8.0 checks the clause, warns at its position and accepts.

## Change

After the with-function's clause bodies are compiled, call
`check_unreachable_clauses` on its problem, as the top-level definition
path does. The original decision tree still drives evaluation and
termination. Checks with cubical boundaries keep the plain compile path.

## Evidence

The differential mutation run below duplicated clauses of the
self-checked specifications. In 22 of its mutants Agda accepted and ag2o
refused an unchecked clause. With this change ag2o accepts the 14 of them
that duplicate a with continuation. The remaining 8 duplicate a `rewrite`
clause or make an absurd clause unreachable. They are still refused,
because those clauses generate auxiliary declarations or have no body to
check.

Probes compared against pinned Agda:

* A well-typed unreachable continuation is accepted. Both checkers warn
  at the same line, and evaluation still uses the first clause.
* An ill-typed or out-of-scope unreachable continuation is rejected
  (`Bool !=< Nat`, `not in scope`).
* The auxiliary test that encoded the old refusal now expects Agda's
  verdict, with the warning at 10:1 in both checkers. A new case rejects
  an ill-typed unreachable clause.
* No verdict changed among the 512 upstream `Succeed` and `Fail` files
  that use `with` or mention unreachable clauses.

## Differential mutation run

A scratch harness mutated each of the 328 non-library specifications
under `agda-oxide/` and `lib/`. The mutations bumped a literal, swapped
booleans or `+`/`*`, replaced `zero`, deleted a clause or a line, dropped
an imported name, duplicated a clause, swapped right-hand sides, and
swapped the sides of `≡`. It checked each mutant with pinned Agda
(`--safe --without-K --double-check`, the `./x check` include paths) and
with ag2o in all four eval modes.

| Outcome | Mutants |
| --- | ---: |
| both reject | 1,834 |
| both accept | 458 |
| Agda rejects, ag2o accepts | 2 |
| Agda accepts, ag2o rejects | 22 |
| eval modes disagree | 0 |

Both wrong acceptances were with-clauses without continuations,
fixed in [`2265`](2265_missing_with_clauses.md). Of the 1,834 common
rejections, 1,609 name the same line and 1,764 are within two lines. The
other rejections report the first error of a different phase. Agda
checks scope first and ag2o checks types first.
