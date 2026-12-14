# Carry small record answers through primitive recursion

A definition such as `fibs (suc k) = advance (fibs k)` returns both
Fibonacci numbers for the next step. A single backedge must update
both from the same previous answer. Recomputing the recursion for
each projection would also charge the input more than once.

Extend the [tail loop representation](1324_record_loops.md) to
one-seed folds. The [erased front end](../../agda-oxide/semantics/jit/runtime/nat_erased.ml)
recovers the shape from the lowered seed and checks the step against
it. The result occupies one to eight words in depth-first field order.
An inactive call skips the seed and its helpers. The loop stores the
remaining count and index followed by the answer words. It reconstructs
the old record over those registers and writes every new word into
disjoint next-state slots. The first word signals completion and the
continuation copies all words into the result slots, as for a tail call.
The entry stays scalar. Two-seed recurrences still require scalar results.

## Evidence

[RecordFold](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) specifies two natural
fields with checked arithmetic. It proves simultaneous updates, the
order of the returned words, overflow and short-budget behavior, and
a charge of n steps on success. It excludes nested helper calls,
arbitrary record layouts and the native ABI. Agda 2.8.0 double checked
the specification and all four Ag2O modes accepted its 770 definitions.
Both checkers rejected four separate mutations that read a newly written
field, swapped the output words, omitted a step charge or ignored the
second field's overflow.

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover nested records,
skipped seeds, repeated projections, helper fuel and a two-seed rejection.
[Erased tests](../../agda-oxide/semantics/jit/runtime/nat_erased_test.ml) exercise the last
admitted width and the first refused one. Before [the HIR comparison harness was removed](1354_native_erased_front_end.md),
we also tested both paths on a development build with
`AGX_FRONT_END_REPORT=1`. All 181 compared backend objects and 40 compared command artifacts
were byte-identical. Some guarded nested examples differed in unused
splits in the textual IR while producing identical host objects.
The shipped implementation uses only the erased front end.

[Measurements and executable checks](../bench/history/2026_12_14_record_folds/README.md)
compare a tail program with a record fold that computes the same answers.
