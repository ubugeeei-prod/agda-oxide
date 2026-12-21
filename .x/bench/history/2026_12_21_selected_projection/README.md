# Reduce one allowed record projection

Release A (8b837ea53) and B (the [change](../../../decisions/3429_selected_projection.md))
checked the pinned standard-library-meta module `Tactic/Solver/Ring/Core.agda`
with its manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced the same output (106 definitions). The
[alternating runs](controls.tsv) averaged 4.3750 and 4.2475 seconds
of user CPU. Maximum resident sizes were 350928896 and 350437376
bytes respectively. Other checks ran concurrently.

The control had 0.02% more retired instructions on average and 0.14%
lower maximum RSS. Concurrent builds affected elapsed and CPU times.
All four evaluators checked the safe witness (16 definitions) and
stopped at the first example in `Tactic/Solver/Ring.lagda.md` after
selecting the natural addition operation. Agda 2.8.0 accepted both.
