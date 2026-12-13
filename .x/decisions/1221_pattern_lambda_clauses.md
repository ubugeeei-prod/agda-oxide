# 1221. Infer a pattern lambda under its own clause patterns

In [detectLitStyle](https://github.com/agda/agda-stdlib-meta/blob/e0a5dd0fb46df9d056b1fe1296afec14e222a8ff/Tactic/Solver/Ring/Core.agda#L149-L164),
an earlier clause splits a term. A later catch-all builds a pair of
extracted naturals and matches on both components. Checking it in the
already split context could reduce the first component to `just 0`,
leaving the dependent type of the second component undetermined. Conversely,
a proof that needs a variable to be zero could pass in that branch even
though the source clause binds an arbitrary variable.

Reuse the existing rewrite clause helper when an earlier pattern
specializes a variable or wildcard in a catch-all with a direct pattern
lambda operand. Check the helper with the original function type and
the clause's own patterns, include it in the termination group and
verify each branch call against the branch target. The new rule excludes
path boundaries, local where blocks, with expressions and using bindings.
The unifier still rejects an undetermined family at a literal argument.

Key helpers by the identity of the original clause node. Specialization
retains this node to track coverage. Multiple clauses of a pattern lambda
share one token. Using the token for lookup could replace the first
branch with the catch-all, accepting an ill-typed branch or a false
computation law. Tests cover both failures and the correct first result.

Agda 2.8.0 with `--safe --double-check` and all four Ag2O evaluators
check the three source laws in `definitions.agda` and agree on seven
positive and nine negative cases. These include incomplete coverage,
an unresolved hole, nondecreasing recursion, an explicit constant pair
input and a proof valid only after an earlier split. Native tests cover
the checker. The pinned `Tactic.Solver.Ring.Core` checks 106 definitions.
Eight importers still stop at the unsupported TC operation `commitTC`.

The [paired measurements](../bench/history/2026_12_14_pattern_lambda_clauses/README.md)
exercise the helper with identical reported results.
