# Wait for the family of a record pattern

At line 366 of `Data.List.Relation.Binary.BagAndSetEquality`, the
lambda in the inverse proof matches `(_ , refl)`. Its argument is
already known to be a dependent pair, but the family of the second
field remains open. Splitting immediately asks the clause checker to
find constructors of a metavariable applied to the first projection.

For a pattern lambda that matches an explicit argument, also wait when
the domain is a defined record whose parameters contain unsolved
metavariables. Inspect the quoted domain at the binder's level, so
omitted hidden arguments stay in scope. The same predicate governs
the first attempt and retries. Reuse the existing postponed lambda,
which preserves the lexical scope and must be checked before the
declaration finishes. If no other operand settles the family, force
the normal clause checks. Ordinary lambdas and variable-only clauses
keep their previous scheduling.

The test is conservative. An open parameter can delay checking even
when the particular nested pattern uses only a known field. Looking
through each constructor telescope and reproducing the nested pattern
resolution here would duplicate work owned by the clause checker.

Agda 2.8.0 and agx both compute the dependent example in
`expression.agda` and the two Boolean branches in the reduced tests.
Both reject missing cases, a wrong branch type, an unconstrained
argument, an incorrect result equality and elimination of a reflexive
equation under `--without-K`. The baseline rejected the dependent
example before it could check the second operand.

Three roots in standard library `2a5a0dec0` previously failed at
the same nested match. All now pass in agx.

| Root under `Data.List` | Definitions |
| --- | ---: |
| `Relation.Binary.BagAndSetEquality` | 233 |
| `Membership.Propositional.Properties.WithK` | 34 |
| `Relation.Binary.Permutation.Propositional.Properties.WithK` | 4 |

[Paired checks of record patterns](../bench/history/2026_12_13_record_pattern_domains/README.md)
