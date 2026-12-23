# Compare deferred calls after a local assignment

In Circle.Induction a comparison at 581:62 kept unfolding
`𝕊¹-induction.r-retraction-lemma`. Both sides were still deferred,
each with nine arguments. One assignment had advanced the solution
counter from 52,768 to 52,769, so earlier openings were unavailable.
The [previous release](3691_solved_map_dependencies.md) exhausted
its step budget there.

During solving, try the existing bounded, read-only comparison of
the original arguments when both calls still carry those exact spines
and the same completed callee. Restrict this to the existing conditions
for comparing copies after an assignment, with at least five arguments
on the left and at most 32 on each side. Congruence suffices only on
a replay-free match. Demand the images as usual on a difference, a
request to solve or a probe cutoff. A function may discard an argument.

In all four modes the new test observes the deferred reducts before
and after an assignment. It checks equal inputs up to eta, a different
result, a discarded input and an unsolved input. The focused tests
passed 226 evaluation and 428 unification cases. The incremental
check passed 9,332 native tests and 477 specifications. Equality's
Parametrised.Tests and Propositional checked 280 and 236 definitions.

A diagnostic run of the deferred comparison passed the former
failure with over 83 million steps left, then expanded a later
quotation. With one job, reference evaluation and
`OCAMLRUNPARAM=o=25`, the external memory monitor stopped the
release run after 65.39 user seconds at 4,746,772,480 bytes peak
RSS, up from 1,276,919,808 at the earlier failure. No inventory
change. Can the later quotation avoid building the full normal form?

See the [control measurements](../bench/history/2026_12_23_deferred_call_arguments/README.md).
