# Check recursive premises at the index supplied by the constructor result

In `singleSubst` from logrel-mltt, the constructor `_,_` builds a
well-formed substitution. Its first input shows that the tail is
well formed, while its result fixes the entire substitution. Comparing
the input first leaves `tail σ` blocked on a hidden argument. Even a
known tail cannot determine the missing head.

Use the ordinary application planner for a unique constructor when
its expected type has the same datatype head and the first written
argument is explicit. Require an initial implicit prefix and a first
explicit premise headed by the same datatype. An argument of this
premise must apply a term to one of the hidden fields recorded by
`linear_index_fields` in the result. The table is indexed from the end
of all fields. A variable at index `i` under `hidden` binders therefore
uses slot `fields - hidden + i`. Charge the work budget for traversing
the remaining implicit binders and the premise application spine.

The planner can compare the expected result before checking independent
arguments. All premises still check at their instantiated types. Neither
conversion nor the solver learns an inverse for `tail`. The ordinary
checks for dependent arguments, incompatible proofs and unsolved goals
remain in force. Written implicit arguments stay on the previous path.

[Measurements and controls](../bench/history/2026_12_14_recursive_index/README.md)
record one remaining rejection with written implicits and the resource
limit on checking the original module.
