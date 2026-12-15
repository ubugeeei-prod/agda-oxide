# 2147. Preserve relevance independently of quantity

Cubical Mini spells the compile-time irrelevant domains of `MFun` and
`MPi` with `@irr`, and uses `@0` on separate clauses. Upstream Agda 2.8.0
accepts `@irr` and `@irrelevant` without enabling erasure. Treat each as
dotted relevance on the entire domain or binder, including when a separate
quantity or tactic is present. Reject repeated relevance or quantity.
When checking lambdas against known types, reject an explicitly irrelevant
binder on a relevant argument even if the body ignores the argument.

Keep the exact consumed relevance tokens in the parse result. This
charges the parser for each occurrence and lets the warning pass mark
just those tokens without adding a source position to every synthetic
binder. An unrelated as-pattern still reaches the existing warning
decision. The first erasure token continues to refer to a quantity.

Pinned Agda 2.8.0 with `--double-check` and the reference, cached,
native and projection evaluators agreed on 22 positive and 26 negative
local probes. These include the discard equation in `grammar.agda`,
runtime leaks, mismatched lambdas, repeated attributes and mixed
quantity order. The unrelated as-pattern probe fails on incomplete
coverage upstream and on an undecided warning locally. Three additional
upstream positives remain unsupported, namely declaration and field
relevance prefixes and the unknown attribute `@irrelevance` which
upstream ignores with a warning. Parser, grammar, concrete, cursor,
warning, expression, elab, pragma and binder suites passed with lint.

Ordinary upstream Agda accepts the pinned Cubical Mini
`Foundations/Notation/Underlying.agda`. On e70e455d this change moves its
first error from the relevance annotation on line 39 to the quantity
warning on line 40. This alone does not earn a package pass.

See the [dotted syntax control](../bench/history/2026_12_16_relevance_attributes/README.md).
