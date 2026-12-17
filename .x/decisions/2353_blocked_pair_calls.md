# 2353. Reconstruct an eta pair under a blocked application

Coproduct cohomology asks for a motive on both fields of a pair.
The expected term consumes the whole pair in a recursor waiting for
a constructor. Unification could already recover the pair inside a
blocked projection, but skipped the same inverse for an ordinary call.

Allow an applied head blocked on a rigid argument into the existing
reconstruction trial. A call waiting on a metavariable can still change
when that metavariable is solved. Leave such calls to normal retries.
Keep both projections of one source, the two-field eta check, inversion
of the complete spine, the scope check and validation of the equation.

The small example calls a function that switches on the first field and
also takes the unsplit pair. Before the change both field orders left
a hole. Both now compute the values checked by Agda 2.8.0. Duplicating
a field, using distinct sources, replacing a field by zero and asking
for a different result all fail in both checkers. The colocated Agda
example checks the computation, without proving the OCaml solver.

See the [four modes and controls](../bench/history/2026_12_17_cubical_coproduct/README.md).
Non-adjacent projections and other record arities remain outside this rule.
