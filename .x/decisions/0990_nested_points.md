# Discharge nested point equations after termination

In `Data.NatPlusOne.MoreNats.AssocNat.Properties` line 19 both sides
of associativity contain nested applications of the point constructor.
The branch checker can already run the outer point clause. A recursive
call on the inner sum waits for the definition under construction.
Both remaining equations were blocked on that definition, even through
a projection and addition. Requiring them to reduce before installing
the clauses rejected the recursor.

For a transparent definition closing its group at an outermost higher
inductive split, allow the final comparison to wait. Require a complete
declaration check including solved holes and size constraints. Every
remaining equation must be unguarded with a side directly blocked on
this definition. Other pending declarations, deferred types and nested
definitions stay on their existing paths.

Install the checked tree and run the normal group checks. After those
succeed, compare each waiting pair at its original level without solving
metavariables. Remove each equation only on success. A mismatch still
fails at the source of the equation. A limit reached in conversion
remains a resource failure.

[The point computation model](../../agda-oxide/semantics/elab/clauses/definitions.agda)
derives the result for arbitrary finite nesting from a one-layer fold
equation. It assumes the point rule and leaves implementation refinement
open. Agda 2.8.0 with double checking and all four agx modes agreed on
a two-layer example and six rejections, including a wrong endpoint on
either side, an unresolved hole and a nondecreasing call. The
[tests](../../agda-oxide/semantics/elab/clauses/definitions_test.ml) also caught
three isolated mutations to eligibility, equality and queue handling.

All four modes now check the six definitions in Properties and the
public re-export. Agda accepted both under the library flags. See
[the timing comparison](../bench/history/2026_12_13_nested_points/README.md).

The closed cube test `flip (surf i j k) = flip (surf i j k)` used to
fail on a pending equation before reaching termination. With the new
order it fails termination. Agda 2.8.0 with double checking reports
`TerminationIssue` on this exact call. Require the specific failure
in the test and keep all six endpoint rejection checks.
