# Coverage differential and every pattern of an absurd clause

Decision [0566](0566_prove_missing_cases_empty_below_the_case.md) changed
how agx decides coverage, and agreed with Agda only on the examples it was
written for. This record adds a generator of pattern-matching definitions,
compares agx with pinned Agda 2.8.0 on its output, and fixes the wrong
acceptances that are not caused by 0566. Those that are caused by 0566 are
left to the next record.

## The generator

The "coverage differential" in
[`clauses_test.ml`](../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
uses a linear congruential generator, so a seed always gives the same
cases. Each case is a module with `Fin`, `_≤_`, `Vec`, `Even`, `T`, a
user-defined `ℤ`, and `Pos`. It defines one function `f` over one to three
variables of type `ℕ`, `Bool`, or `ℤ`, some of them hidden, followed by
one to three arguments of these families. Their indices are variables,
`suc` of a variable, or constants, and `_≡_` relates two of them.

The generator grows a random split tree using first-order unification with
K, and prints each leaf as a clause:

- a variable that the tree split shows its constructor;
- a variable that unification determined shows a wildcard, a dot pattern,
  or its constructor, unless a split or an empty variable lies below it;
- a leaf whose split variable has no possible constructor becomes an
  absurd clause.

A dot pattern that mentions an unbound variable becomes a wildcard. An
ordinary case then gets zero, one, or two mutations. A mutation drops an
absurd clause or any clause, replaces a subpattern with a wildcard, a
sibling constructor, or an absurd pattern, or moves a clause to the front.
A targeted case, half of them, grows a deeper tree and drops each absurd
clause with probability 60%. Its missing cases are then empty only through
splits that the remaining clauses may or may not suggest.

`AGX_COVERAGE_DUMP=dir AGX_COVERAGE_SEED=s AGX_COVERAGE_COUNT=n` writes
the cases to `dir` and prints agx's verdicts. Agda's verdicts come from
`agda --no-libraries` on each file. The test pins Agda's verdicts on the
3,000 cases from seed 3, together with the digest of their sources.

## Results

Seeds 1 and 2 ran before the targeted cases existed, with 2,500 cases
each. Seeds 3 and 4 ran with the final generator, with 3,000 cases each.

| Seed | Cases | Both accept | Both reject | agx only accepts | agx only rejects |
| --- | --- | --- | --- | --- | --- |
| 1 | 2,500 | 2,028 | 399 → 422 | 23 → 0 | 50 |
| 2 | 2,500 | 2,064 | 390 → 391 | 1 → 0 | 45 |
| 3 | 3,000 | 2,709 | 238 | 1 | 52 |
| 4 | 3,000 | 2,668 | 272 | 1 | 59 |

The arrows show the effect of the fix below.

Every wrong rejection is agx's refusal of a clause that no case reaches.
Agda only warns about such a clause, and agx refuses it because it never
checks it ([0064](0064_elaboration_to_case_trees.md),
[0504](0504_agda_warnings.md)). The test counts these, 52 for seed 3.

## Absurd clauses

All 24 wrong acceptances in seeds 1 and 2 were absurd clauses. agx closed
an absurd clause at its first absurd pattern, so it never looked at the
others:

```agda
f : (x0 : ℤ) → Fin zero → 1 ≤ 0 → 1 ≤ 1 → ℕ
f _ () _ ()                 -- Agda: [ShouldBeEmpty] 1 ≤ 1

f : (x0 x1 : ℕ) → Fin x0 → Even x0 → ℕ
f zero a1 () (ess _)        -- Agda: [ImpossibleConstructor] ess
```

Agda checks each clause's left-hand side on its own, so every absurd
pattern needs an empty type and every constructor pattern a possible case.
`Clauses.other_absurd_patterns` now continues an absurd clause alone past
its first absurd pattern whenever the clause has further constructor,
literal, or absurd patterns. The continuation runs with the new
`Absurd_rest` clause mode. In that mode a missing case is unreachable and
an absurd clause without a body ends successfully. The clause counts as
used only when some continuation reaches its end. A clause whose
constructor patterns no case allows therefore stays unused, and agx
reports it as unreachable. The continuation runs in the context of the
branch, which can be more specific than the clause's own. A clause that is
possible in some other branch is marked used there. Decision
[0615](0615_choose_coverage_splits_as_upstream.md) moves this check to the
root of the definition, because a branch can make a type empty that is
inhabited in the clause's own context.

## Open: order-dependent coverage

Two wrong acceptances remain. Seed 3, case `C1792`, is an exception named
in the test:

```agda
f : (x0 : ℕ) → {x1 : ℕ} → (x2 : Bool) → x0 ≤ suc x1 → Fin x1 → x0 ≡ x1 → ℕ
f .(suc a6) {(suc a6)} true (s≤s _) fzero refl = zero
f _ false (s≤s a12) fzero refl = zero
…
```

Agda splits `x0` first and reports `f .zero false z≤n x x₁` missing. Its
missing cases are dropped only when a type in their telescope has no
constructor, and here `Fin x1` needs `x1 = zero` from the equation first.
agx splits `x1` first and finds `Fin zero` empty. The definition is total.
Agda's split order follows its internal clause patterns, so the divergence
is about conformance, not soundness.

Seed 4, case `C2339`, is caused by 0566. Agda reports
`f (suc zero) (suc x1) .0 refl x x₁` missing, where `x : 2 ≤ 1`.
`prove_empty_branch` shows the case empty by splitting `x` twice. Agda's
`cover` never backtracks on a missing case. It skips a blocking variable
only when the split would produce a constructor that no candidate clause
uses at that position and whose branch is not empty (`split'` with
`NoAllowPartialCover`). It then drops the missing cases whose telescope
has an empty type. The 0566 trace shows that rule at work, not a search
below the missing case.

This is executable conformance evidence on generated inputs. It does not
cover `with`, copatterns, literals, records, or `--without-K`.
