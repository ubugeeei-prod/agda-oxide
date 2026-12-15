# Resolve branch constructors with the enclosing application

In `Graded/Usage/Properties/Zero-one.agda` the alternate inversion
lemma uses an overloaded constructor as the function to the left of
`$`. Its final argument is a case expression whose clauses use
overloaded constructors too. At `159f9049` checking the last branch
fails at line 222, column 13.

For the smaller example `app (step x) (case x λ where …)`, the
application result can choose the owner of `step`. Comparing that
result requires the case function. Finishing the auxiliary function
first used to demand a choice for every overloaded constructor in
its branches before the function was available.

In a nested pattern lambda with a pending equation, compare the
metavariable at the head of its result with the input of a pending
overloaded constructor. If they match, finish the branch obligations
at the enclosing declaration. Its range covers the auxiliary function.
The match controls scheduling only. Each inspected choice costs a
checker step. Ordinary coverage, constructor selection, argument
checking and final goal checks still run.

Agda 2.8.0 and Ag2O agree on both result types and reject a wrong
field, a conflicting qualified constructor, a hole, a missing clause,
an unresolved target and a constant scrutinee that leaves the result
family ambiguous. The colocated `ConstructorChoice.preserves-input`
proof checks both branches by reduction. It specifies the example's
behavior. It does not establish refinement of the elaborator.

The [original module and control measurements](../bench/history/2026_12_16_lambda_branches/README.md)
use the unchanged resource limits. Cases where the two types have
different flexible heads remain outside this scheduling rule.
