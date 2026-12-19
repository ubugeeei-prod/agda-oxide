# Preserve a restricted function at a goal head

Cubical Mini asks for the type of a macro hole and reduces the result
while excluding four definitions from unfolding. An earlier evaluation
turned the goal into a product before the macro could inspect its name.
Agda 2.8.0 checks the input of `tcReduce` with all definitions available
and then reduces the instantiated term under the requested policy.
See `Agda/TypeChecking/Unquote.hs` in the pinned source.

Keep the syntax of a checked clause result when the hole belongs to
the direct right-hand side. Require a rigid context, no exposed patterns,
and conversion to the goal. Under a function exclusion, unquote and
check each reduction operand. A product or an application headed by an
excluded function is already in weak head form. Reflect that checked
term before evaluation. Reject withheld operands and other heads.

This admits at most 16 ordinary function entries with checked bodies,
no builtins and no rewrite rules. Keep projection exclusions separate.
Limit inference and the left side of unification to fresh tactic holes.
Arbitrary restricted conversion and normalization remain unsupported.
An unsupported operation cannot be recovered through `catchTC`.

Agda 2.8.0 and the release checker accept the closed and parameterized
examples. The metaprogram, quotation and elaboration suites passed.
[Measurements and replay](../bench/history/2026_12_19_restricted_goal_heads/README.md)
cover an existing reflection client and the preceding package changes.
The first `hlevel!` in `Structures.n-Type` still has an unresolved
implicit argument, also seen with a direct application of `hlevel 2`.
The module remains outside the count.
