# 2347. Check a dependent index before its final lambda

The type of the index selects the type of a proof in applications such
as `wrap zero λ p → p i0`. With an unknown carrier for `p`, ordinary
application checking can guess a function where the result demands a
path. In ZCohomology.Properties the lambda in each branch of
`isOfHLevel↑∙∙` instead became a postponed metavariable. Inspecting the
solution during type and termination checking expanded large transports.

In lossy cubical checking, continue planning after consuming a relevant
explicit index when a final explicit lambda has a function type over
an earlier parameter. Require the result to be independent of that
lambda. The existing planner can now learn the carrier from the target
before checking the body. All arguments remain checked in their
original positions. No evaluation or recursion rules change.

The path example failed before this change. Pinned Agda 2.8.0 and all
four evaluator modes agree on it, an ordinary function, a wrong point,
a mismatched index and an unresolved body. Both positives pass with
538 steps per module and exhaust the Nat import at 537. The forced
kernel, elaboration and upstream fixture checks passed 3,124 cases in
698 reports. See [measurements](../bench/history/2026_12_17_cubical_indexed_lambda/README.md).

More general function domains and results that depend on the final
proof remain outside this rule.
