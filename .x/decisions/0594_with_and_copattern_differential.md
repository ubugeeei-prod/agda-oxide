# With and copattern differential

The proof lane looks for wrong acceptances with generated programs that are
compared against pinned Agda 2.8.0. This record covers coverage and
checking of `with` abstraction and of definitions by copatterns. Compat
lane A's coverage differential covers constructor splitting, with indexed
families, absurd patterns, and dot patterns, and has no `with` or
copatterns, so the two do not overlap.

## What is tested

The "with and copattern differential" case in
[`copatterns_test.ml`](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
generates 3,000 modules from seed 2. Each defines `Vec`, a coinductive
`Stream`, a record `Pair`, `not`, `isZero`, and a lemma `n + zero ≡ n`.
Then it has one or two of the following:

- `with` on a Boolean, nested with a `with` on a number in one branch;
- `with` on two values at once, with four branches;
- `with … in eq`, sometimes passing `eq` to a function that only accepts a
  proof that the number is zero;
- `with b` or `with not b` against the goal `not (not b) ≡ b`, which only
  the first abstracts so that `refl` checks;
- `rewrite` by the lemma at `n` or at the wrong `suc n`;
- `with` below a constructor pattern of `Vec`;
- a stream by copatterns, flat or with deep copatterns;
- `Pair` by copatterns, splitting under one projection or using `with`
  there;
- a copattern lambda.

Each clause is dropped one time in six, which leaves a case or a
projection missing. Pinned Agda 2.8.0 accepts 1,273 cases and rejects
1,727. Most rejections are `CoverageIssue`; the others are
`TerminationIssue` (a stream that lost its guarded clause),
`UnequalTerms`, `MissingWithClauses`, `ParseError`, and
`MissingDefinitions`. agx agrees on every case. An unpinned run of 1,500
cases from seed 1 also agreed on every case. The test pins the verdicts
and the digest of the sources. `AGX_WITH_DUMP`, `AGX_WITH_SEED`, and
`AGX_WITH_COUNT` write the cases of another seed to a directory with agx's
verdicts.

The generator never produces overlapping clauses. agx rejects an
unreachable clause that Agda only warns about (decisions 0064 and 0504),
so overlapping clauses would give known wrong rejections and nothing
new. This is executable conformance evidence on generated inputs. It
does not cover `with` on indexed values that refine other arguments,
`rewrite` with several equations, or copatterns of records with
parameters.
