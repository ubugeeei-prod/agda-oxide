# Separate first readback from opening a family

Keep the evaluator unchanged for this investigation. The
[measurements at 7104066c](../bench/history/2026_12_13_cubical_expansion/README.md)
separate three sources of work that a single count of projections hides.
The counts are inclusive. A fresh variable search can run during a
quotation, and a quotation can run while checking another field.

1. **First projected readback.** In the upstream AbGroup.Base prefix
   through line 220, three projected IsAbGroup.isGroup lines each consumed
   13,857,324 steps. Each time, the observer saw 13,433,324 of them inside
   repeated reads of a completed value at the same binder level. Try
   bounded sharing within one [projected line](../../agda-oxide/semantics/core/eval/eval_fields.ml#L381)
   first. The plain recursive quote used there precedes the exported
   shared quote in the module. Check the prefix through line 216 as a
   control and include the full resource-limited root. A smaller number
   of steps can still increase peak memory by reaching later work.
2. **Freshness for transport.** In the separate upstream Woset case,
   bound visits consumed 84.77 million steps. Almost all line openings
   occurred outside the eligible scope of [record-line reuse](0963_open_record_lines.md).
   Test a bound on the live values needed by the dependent projection
   or short-lived reuse within one stable operand evaluation. Include
   the two bindings of [the second projection](0939_woset_projection.md)
   and Slice.Base. A wider comparison cache alone cannot reach this work.
3. **First face readback.** In the pinned fillCube4 case, reuse between
   sibling faces is already effective. The first heavy operand costs
   404,741 steps. A second table observing misses found 138,831 steps
   below repeated reads. Test bounded replacement within the readback
   and separately test restricting a closure before reading it back.
   Measure the first construction, every map, comparison and any fallback.
   Keep the overlapping-face ordering and proof obligations of
   [the existing specialization](0960_face_operands.md).
4. **Repeated dependency analysis.** In Cubes.Subtypes, 406,070 steps
   were in repeat requests for a definition's nonvariant arguments in
   one conversion. Test local reuse independently. Verify the definition,
   visible aliases, rewriting and the state of solutions and trials
   before consuming a result. The marker in this experiment records
   locality only. It is not a validity check.

These are proposed experiments. The observer never supplies a value,
term, bound or mask. Dependent JIT Language Specification v0.1 §§14.5–14.7
and 22 motivate a guarded fallback, a reference comparison and explicit
accounting for first demand. For each experiment, compare reference
results including failures, blocked terms and solved metas. Preserve
depth and resource checks and discard partial results on failure.
Whether reducing first readback makes either incomplete root finish
within the current budget remains open. So does the cause of the small
step drift between the CLI meter and instrumented builds.
