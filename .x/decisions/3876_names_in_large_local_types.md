# Keep the names in a local type that is too large to evaluate

`DomainTheory/Examples/Ordinals` of TypeTopology ran out of steps at 130:10 and used up to
73 GB. The module defines `Ordinals-DCPO`, a record of the ordinals and the proofs that
they form a domain. Two readings wrote these proofs out.

## The variables of a value

Before a metavariable `?F a b` is solved with a value, the checker drops the arguments
that the value does not mention. It read the value back only to list its variables. For
`sup (family α)` this alone took the whole budget.

[`support`](../../agda-oxide/semantics/core/unify/unify_rigid_patterns.ml) now limits this
reading to 2^22 steps. After that it reads the value with the names of its calls, which
took 68 steps here. The names list every variable that a call is given, also one that its
result does not use. So an argument can stay that could have been dropped, but no needed
argument is dropped.

## The type of a local name

A pattern in a lambda, as in `λ (B , β , scb) → …`, defines a function for each of its
names. Its type is read back, abstracted over the context and evaluated at every use. The
type of `scb` mentions `Ordinals-DCPO`. As a term it had 388,314 nodes, because equal
parts are shared. Evaluation does not see the sharing and visits every copy, more than
100 million. Building constructors and unfinished calls costs no step, so the budget did
not stop this either.

[`Eval.quote_local`](../../agda-oxide/semantics/core/eval/eval.ml) counts the nodes
with every copy, up to 2^20. A type above this is read again with the names of its calls.
It serves the types of pattern names and of the context variables they are abstracted over.
The two terms are the same type. Smaller types are written as before.

The [specification](../../agda-oxide/semantics/core/term/term_occurrences.agda) proves for
trees that the count ends within the limit exactly if the limit covers every node.

## Not changed

- Evaluation itself could share the copies. That would add a table or a test to the
  hottest path of the checker, for terms that are better not built.
- A solution that is written out in full can grow in the same way. With the two changes
  above none of the examined modules reached this case.

[Measurements](../bench/history/2026_12_27_large_local_types/README.md).
