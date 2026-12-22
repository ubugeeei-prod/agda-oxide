# Check the dependencies of distinct blocked fields

Keep the full readback required by [3576](3576_blocked_pair_settlement.md)
whenever the dependency check is inconclusive. In an ordinary, stable
unique-inference context, try the existing observed-dependency check
first for two distinct completed heads blocked on rigid arguments.
The check accounts for the store prefix, local definitions, solved
metavariables and captures. An open dependency still needs readback.
Do not cap that query or leave a closed pair pending at the limit.

In TypeTopology's Circle.Induction the two fields headed by
`from-Σ-＝'` and `transport` repeat a large proof. A diagnostic run
certified both queries at 17,528 metas in 5,769 charged steps each.
The earlier full scan crossed the diagnostic heap guard at that store
size. A later pair at 17,781 metas still needs the fallback. This does
not establish acceptance of the module.

The focused test checks incomplete heads, repeated heads, an open tail,
its solution and a rollback trail in all four evaluators. The release
checked all 42 definitions of agda-unimath's `subfinite-indexing` in
each mode with identical output at default limits.

See the [control measurements](../bench/history/2026_12_22_distinct_blocked_dependencies/README.md).
