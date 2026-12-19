# 2771. Stop a transparent alias at an excluded function

A goal with `is-groupoid X` uses a plain clause returning the
partial application `is-of-hlevel 3`. The tactic excludes
`is-of-hlevel` from reduction. The product rule for a notation
projection does not cover an ordinary definition.

When reducing explicit checked syntax, allow one unsealed function
without a builtin, rewrite rule or case split. Consume only the
clause binders supplied by the call. Require the body to have an
excluded definition as its literal head, substitute the consumed
arguments and apply the remaining arguments without evaluating them.
An exclusion of the alias itself still takes priority.

Agda 2.8.0 and the release build return the fixed index of an alias.
Both reject a different index and preserve the alias when excluded. See the
[control](../bench/history/2026_12_19_restricted_alias/README.md).
