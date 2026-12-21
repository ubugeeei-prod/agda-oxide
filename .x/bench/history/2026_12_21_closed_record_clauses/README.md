# Reflect closed record bindings as single clauses

Release A (abe60bb46) and B (the [change](../../../decisions/3427_closed_record_clauses.md))
checked the pinned standard-library-meta module `Tactic/Solver/Ring/Core.agda`
with its manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced the same output (106 definitions). The
[alternating runs](controls.tsv) averaged 3.7950 and 3.4050 seconds
of user CPU. Maximum resident sizes were 350208000 and 352288768
bytes respectively. Other checks ran concurrently.

The first baseline overlapped a build. Peak RSS grew by 0.6% and mean
retired instructions fell by 0.1%. The timing spread precludes a speed
claim. This control covers the solver dependency. The new reflection
case is exercised by `reflection_definitions.agda` (11 definitions) and
by the still incomplete literate ring solver in each local mode.
