# Transport a returned proof through a rewrite chain

An enclosing proof returned directly from a local helper can mention
several left endpoints. The last rewrite alone cannot transport the
proof. Collect the returned variable alongside arguments used by later
equations. Each auxiliary telescope transports only affected types and
retains the usual check of its application to the original arguments.

Agda 2.8.0 with `--double-check` and the checker agree on the three-index
reduction from Unascribed NbE Completeness. They reject changing the
middle endpoint and accept a second example where both the returned
proof and an argument of the next equation need transport. The clauses,
abstraction, declarations, metas and elab suites passed. More complex
right-hand sides with local declarations remain outside this change.

Average user CPU differed by 0.0075 seconds and peak RSS rose by
212,992 bytes on the control.

See the [control measurements](../bench/history/2026_12_18_return_rewrite_chain/README.md).
