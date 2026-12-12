# Infer the arguments of two AVL membership proofs

## Specialize the proof before its indices

Standard library v2.4 applies `×-transitive Eq.trans ≡-trans`. The
[rigid relation comparison](0130_rigid_hidden_relation_arguments.md)
fails because equality transitivity has two more hidden parameters than
the required proof. Inserting every implicit argument also replaces
the three indices needed to infer the relation.

After the whole-type comparison fails, try inserting only the difference
in implicit arities. Keep the ordinary metavariable scope. Skip the
trial for a prefix requiring a tactic, erasure or irrelevant evidence.
Commit only a completed comparison, then register each inserted argument's
type and quantity obligations. The fallback sees no speculative solutions,
new metavariables or postponed equations.

## Recognize a constructor forwarded by an alias

The set proof subsequently compares `insert y tt _` with `insert y tt s`.
The clause for insert returns `tree $′ …`. The [inverse](0550_injectivity_inversion_in_unify.md)
could not see that constructor because `_$′_` forwards arguments to `_$_`.
Carry surplus arguments through aliases and charge for them on each
unfolding. When an alias applies its input, a syntactic constructor keeps
its head. A function variable still has an unknown result. This preserves
the guard against comparing arguments when a call may return itself.

## Evidence and limits

Agda 2.8.0 and agx agree on four positive and six negative reduced
programs, including a free parameter, a reversed relation and a function
variable in place of the constructor. Agda ran with `--safe --double-check`.
The expression and metavariable suites retain the two regressions.

Agda's ordinary check accepted Data.Tree.AVL.Sets.Membership.Properties
and its imports. A separate `--double-check` run stopped in
Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.HeadTail at line 72
with `UnequalTerms`. The internal check of the complete dependency graph
remains open. All four agx evaluators checked the map proof (157 definitions)
and set proof (101 definitions).

[Paired measurements](../bench/history/2026_12_13_avl_membership/README.md)
cover their common dependency.
