# Retain completed calls across top-level constructor splits

Release A (95e18df3d) and B (the [change](../../../decisions/3290_top_level_split_targets.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1775 and 1.1100 seconds
of user CPU. Maximum resident sizes were 201981952 and 202604544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8500
and 2.1375 seconds with peak resident sizes of 273186816 and 273793024 bytes.

Function-universe took 15.5% more mean CPU in this batch. With less
variation [Substitution](substitution_repeat.tsv) took 0.9575 s for
both builds (peaks 203177984 and 203669504 bytes), and
[Function-universe](function_universe_repeat.tsv) took 1.7925 and
1.8375 s (+2.5%, peaks 274497536 and 272318464 bytes). Instruction
counts on that repeat moved by +0.24% and -0.05% respectively.
Outputs matched. A small CPU regression on this control is possible.

For a [direct split](split.tsv), use the top-level case from
`clauses_proof_elimination_test.ml` with depth 16, module Test and just
`--without-K` in Test.agda. Agda 2.8.0 accepted it with double checking.
Both builds checked eight definitions with identical output under the
default limits in reference mode with one job. Average retired instructions
fell from 7019622259 to 108720120 and peak RSS from 103120896 to
17088512 bytes. The timer rounds B's user CPU to zero.

With the pinned UniMath descriptor, A hit the external memory guard
on Pisano periods at 4633378816 bytes. B reached conversion and
exhausted the checker step budget at 3308863488 bytes. Neither counts
as a package success.
