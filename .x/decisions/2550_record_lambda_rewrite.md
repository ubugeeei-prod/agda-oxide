# Transport enclosing arguments used by record field lambdas

A local helper can return a record after rewriting a type family.
A field lambda may pass a proof from the enclosing scope to a global
function at the rewritten family. Include such arguments in the
existing transport pass. Exclude the lambda's own named binders and
skip pattern or declaration binders. The auxiliary telescope and each
field body still need to check.

Agda 2.8.0 with `--double-check` and the checker accept the captured
proof and reject passing a shadowing natural number. The abstraction,
clauses, declarations, metas and elab suites passed. The pinned Mint
Soundness Box input now checks all 402 definitions. Pattern lambdas
and local binder declarations remain outside this extension.

The measured control used 0.025 seconds more user CPU on average with
fewer retired instructions. The effect on large record literals remains
unmeasured.

See the [control measurements](../bench/history/2026_12_18_record_lambda_rewrite/README.md).
