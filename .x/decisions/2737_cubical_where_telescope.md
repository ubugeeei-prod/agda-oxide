# 2737. Infer local helper telescopes from cubical uses

Two local helpers with signatures written as `_` need the enclosing
use before their patterns can split. The vector predicate passes
`go` to a composition section. The result of the enclosing application
constrains that operand. Settle pending constructor and lambda
obligations before the final local retry, even when the equation
queue is empty.

The proof in Structures.DecProp passes the erased function `li` to
function extensionality. Extend the [erased helper retry](2590_erased_record_split.md)
to a cubical helper whose whole type remains flexible. Keep the
existing erased-owner check and re-enter its erased position on retry.
All clauses must still check and unresolved constraints still fail.

Agda 2.8.0 and the release accept the inferred erased function, reject
runtime use and reject a bad return type in the second clause.
The [package runs and control](../bench/history/2026_12_19_cubical_mini_where_helpers/README.md)
exercise both cases.
