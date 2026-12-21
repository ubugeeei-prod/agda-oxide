# 3174. Replay solved field projections in generated clauses

A generated clause introduces aliases after its scrutinee and
constructor fields. A solved hole created under extendContext can
refer to one of those fields. Check the saved syntax, root context,
binder relevance, alias order, solution and result type before
replaying the local variable. Keep the existing refusal for stale
or unsolved holes and for changed telescopes.

Can a reversible constructor inquiry supply this telescope and
keep its local branch obligations scoped? See the
[measurements](../bench/history/2026_12_21_generated_clause_fields/README.md).
