# Supply the result of a constant family before running a proof macro

In Tactic.Nat.Subtract.By line 34, the last proof in a chain under
`sym $` needs an endpoint fixed by the enclosing equality. The reduced
`apply sym (join first prove)` failed where `sym (join first prove)`
succeeded. Agda 2.8.0 accepts both with the default options.

Use the existing application check for a final result of the form
`B x` when a direct proof macro or a call consuming one is checked
against an equality. Check the waiting function first. If B has
become a lambda that ignores x, try to equate its result with the
expected equality before checking the proof. Preserve the final
application check even when that comparison succeeds. Keep the
lossy-mode restriction for the earlier path and clause case.

The reduced example now checks. Replacing the target with an
unequal pair fails in both checkers. All 84 metaprogramming cases
and the reflection differential pass. The original module advances
to a missing index before a proof at line 65.
See the [ByEq comparison](../bench/history/2026_12_17_applied_proofs/README.md).
