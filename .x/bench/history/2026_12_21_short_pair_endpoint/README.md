# Refine an index in the first tail of a dependent pair

Graded Type Theory's `Substitution/Introductions/Lift.agda` had
stopped at 129:11 when splitting an equality with a variable on one
side and the first field of a tail on the other. The candidate checked
2,855 definitions in reference mode using the pinned source, one job
and the default budgets (137.48 s elapsed, 128.11 s user and
2,810,068,992 bytes peak RSS). Full mode coverage is tracked separately.

Both orientations of the reduced case now check and the false
conclusion still fails, as in Agda 2.8.0 with double checking.
The lint audit and 1,288 native cases passed.

The [alternating runs](controls.tsv) use the pinned OxCaml release
profile on Abstract Binding Trees' `src/Substitution.agda` in
reference mode with one job. A includes the preceding map argument
change. B also dispatches the shorter projection chain to tail
refinement. All eight checked 154 definitions. Mean user CPU was
1.570 and 1.563 s respectively. Peak RSS rose from 202,768,384 to
203,276,288 bytes.
