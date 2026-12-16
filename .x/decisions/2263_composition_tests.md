# 2263. Test the prerequisites of record composition

The [field filler](2253_dependent_record_compositions.md) has source
examples and a specification. The full proof inventory on e075573c3
also requires a test beside the new evaluator module. Both native jobs
in [CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49739550121)
stopped at that check.

Register [two cases](../../agda-oxide/semantics/core/eval/eval_compositions_test.ml)
in the existing evaluator executable. Verify that a missing union, sealed
operation or incompatible interval prevents composition. Check that the
family universe is read from the requested parameter only when present.
The 149 evaluator cases, core formatting and source length check pass.
All 358 implementation paths have test companions. The general universe
composition question from 2253 remains open.
