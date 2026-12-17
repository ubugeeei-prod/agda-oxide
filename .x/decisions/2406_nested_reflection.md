# Keep reflected indices across nested pattern lambdas

The equality derivation for X86.Common checks a pattern lambda in
a lambda inside a generated clause. A reflected index can refer to
any of those three scopes. The [original reader](1428_reflected_clauses.md)
required the context of the tactic itself.

Collect the ordinary binders since the previous clause in de Bruijn
order, omitting inserted lambdas and local definitions. Append the
enclosing telescope's slots. Resolve new pattern variables only in
the new clause, then put their slots before the inherited slots. The
original tactic context still supplies any remaining indices. Charge
the binder traversal and inherited slot copies to the checker budget.
Retain ordinary coverage and dot checks, the known function target
requirement and refusal to generate definitions under catchTC.

Agda 2.8.0 and Ag2O agree on the three possible selections from a
nested example with a repeated name. Both reject a wrong equation
and an out-of-scope index. The [model](../../agda-oxide/semantics/elab/reflection/reflected_clauses.agda)
proves lookup preservation under a prefix of new slots. See the
[ByEq comparison](../bench/history/2026_12_17_nested_reflection/README.md).
