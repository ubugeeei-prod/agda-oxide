# 1607. Split expression checking by judgment

The 4,490-line implementation combined bidirectional checking, local
inference, application spines, postponed problems and boundary checks.
Keep `Expression.check`, `infer`, do notation and the recursive entry
points together. Move domain-specific work into colocated modules.

- `expression_binders` checks lambda binders, arrows and function types.
- `expression_arguments` decomposes heads, selects postfix projections and
  checks argument spines, including instance insertion.
- `expression_trees` checks mixfix trees and dispatches application heads.
- `expression_relations` prepares equivalence and composition operands.
- `expression_systems` checks path endpoints, Kan operations and faces.
- `expression_records` checks record expressions, updates and postponed
  constructor, record and lambda obligations.
- `expression_waiting` decides when checking must wait for more information.
- `expression_context` supplies contextual evidence and the types of the
  recursive operations shared across these rules.

One immutable record closes the recursive calls during module
initialisation. Its seven portable functions receive the session and
context at each call. No callback is added to the session, no closure is
built to enter a module, and the existing ticks and depth checks remain
at their original judgments. A recursive module and functors compiled
and passed the same tests, but the resulting calls allocated 4.33% more
on the original specification. The [chosen representation](../bench/history/2026_12_15_expression_rules/README.md)
increased allocation by 0.35% with fewer retired instructions.

## Evidence

The test entry point registers the same cases in the same order. Joining
the ten suite bodies with their original separators recovered the six
previous bodies byte for byte. The 112 expression cases and 127 related
head, operator, proof and relevance controls passed.

The original proof examples moved with their rules. Re-export the moved
declarations from `expression.agda` and keep the named continuation and
literal examples there. The new endpoint model proves both ends of a
path agree with the required values, including the consequence for a
constant body. This is a specification of the obligations alone.
Agda 2.8.0 checked all nine modules with `--safe --without-K` ignoring
interfaces. Agda Oxide checked each root separately in all four modes.

Replaying the original unsplit proof and 57 additional probes preserved
declarations, step counts, one-step-short resource failures and typing
diagnostics across all four modes. The longest new source has 604 lines.
Remove the previous migration allowance for `expression.ml`.
