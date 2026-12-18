# Retry a local split when its index moves to a later helper

A helper's signature hole can be assigned to an implicit argument of
a later definition. The count of open metas in the original range
then falls, but the index is still unknown. A premature retry of
equiv in STLCSubst.Semantics.Rules failed at the first here pattern.

Allow an already postponed local definition to wait again on that
retry. It records the new open count. The final pass still disables
the queue and checks the actual split after the enclosing use.

Agda 2.8.0 with double checking and the release checker accept the
reduced case and its computation proof. They reject a wrong result,
recursion, a hole and a missing use. Definition, clause, elaboration
and differential tests passed. The pinned split passes and leaves
a separate unresolved operand in the substitution on line 143.

See the [control measurements](../bench/history/2026_12_18_local_split_aliases/README.md).
