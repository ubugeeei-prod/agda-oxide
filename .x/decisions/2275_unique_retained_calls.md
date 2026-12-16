# Compare retained calls by their arguments in unique mode

TypeTopology's `UF/Size.lagda` blocks 432 of the project's 524 unchecked
files. It exhausted the 100-million-step budget in `Lift-is-section`.
A local definition `e = Lift-is-embedding ua` occurs as `e Y` in both the
unfolded `F Y` and the type written for `f`. Each side evaluated `e Y` to
a large unfolded proof. Conversion then compared the two copies
structurally, and meta solutions renamed their full normal forms. Agda
2.8.0 compares the two applications syntactically first
([`checkSyntacticEquality`](../fixtures/git/agda/src/full/Agda/TypeChecking/Conversion.hs))
and never unfolds `e`.

Elaboration sessions now retain calls without inferring from them, as
[decision 1085](1085_lossy_unification.md) already does for
`--lossy-unification`. Only a call of a definition whose clauses do not
match, as a proof term usually does, is wrapped, and only when it
unfolds to a lambda, a Pi type or an applied rigid or definition head.
Variables, projections, constructors, literals, sorts, levels and
blocked calls stay visible to pattern, constructor and inversion checks.
Cubical sessions keep the previous representation, because their path
comparisons read unfolded lines. Unique mode decides before building the
spine and does not charge steps for retaining.

[`Unify_calls.same_call`](../../agda-oxide/semantics/core/unify/unify_calls.ml)
compares two retained calls of one definition before conversion
unfolds them. It reads solved metavariables and normalized levels,
assigns nothing and spends at most 256 steps. Equal arguments give equal
calls by congruence. Any difference leaves ordinary conversion in charge.
This adds a sound shortcut without inferring arguments from calls.
Renaming a meta solution first renames the unfolded value as before,
with at most 8,192 steps. Only when that runs out does it keep the
retained call, if the call fits the solution's scope. Always keeping
the call made solutions re-unfold at every use: agda-unimath's
`set-truncations` then retired 35% more instructions.
Termination checking compares reduced shapes, so it evaluates with
retention switched off.

All native tests passed, including three new
[unifier cases](../../agda-oxide/semantics/core/unify/unify_calls_test.ml).
One compares two copies of a balanced tree of depth 40 under a
4,096-step budget. The plain values exhaust the budget, and the retained
calls compare at once. `UF/Size.lagda` checks 295 definitions in
0.93 user seconds. It also needs the
[open level atoms](2252_open_level_atoms.md) change.

Retired instructions with one job, release builds of `510c558e2` and
this change on an Apple M-series host under shared load:

| Module | Before | After |
| --- | ---: | ---: |
| agda-unimath `foundation/set-truncations` | 26,411,359,134 | 24,417,182,003 |
| agda-unimath `foundation/equivalences` | 7,510,777,564 | 7,802,340,213 |
| stdlib-meta `Class/Convertible` | 35,943,570,883 | 37,723,742,178 |
| TypeTopology `UF/Embeddings` | 4,199,690,521 | 4,168,946,859 |
| TypeTopology `Ordinals/Type` | 5,256,746,000 | 5,269,814,054 |

The increases of 4% and 5% are regressions kept for the coverage
gain. A TypeTopology sweep accepted 180 paths outside the recorded list.
