# Report depth exhaustion during record emptiness checks

[The mutation audit](0744_health_mutation_checks.md) left the bound on
recursive field search untested. In `16412b9e`, reaching the bound returned
`false`. An absurd pattern on 33 nested boxes around the empty type then
failed with a typing diagnostic claiming that a constructor applied.
The search had stopped before inspecting the empty field.

Keep the [eta-record search](0086_empty_records.md) bounded to 32 field
descents. Raise `Resource_exhausted Depth` when a further descent is
required. A fieldless record requires no descent, so its constructor can
still refute an absurd pattern at the boundary.

The [index tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
build `record Box (A : Set) : Set where field get : A` and check
`elim ()` from a nested box to the empty type. The following outcomes
use Agda 2.8.0 with `--no-libraries --double-check`.

| Innermost type | Layers | Agda | agx before | agx after |
| --- | ---: | --- | --- | --- |
| Empty datatype | 31, 32 | Accepted | Accepted | Accepted |
| Empty datatype | 33, 34 | Accepted | Typing | Resource |
| Fieldless record | 32 | ShouldBeEmpty | Typing | Typing |

The new test failed against the original implementation. With the fixed
implementation held constant, mutating `indices.ml` against `indices_test.ml`
detected 141 of 236 mutations before adding the test and 149 afterwards.
Survivors fell from 95 to 87. Neither run excluded a site or timed out.
All 33 native index cases passed with mutations disabled. The clause suite
and its differential also passed. The [performance check](../bench/history/2026_12_12_record_emptiness/README.md)
compares identical successful checks.

Programs beyond this bound remain a compatibility gap. Whether a worklist
can extend the search within a fixed memory and work budget remains open.
