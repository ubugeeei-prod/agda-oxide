# Preserve the syntax of inferred predecessors and local instances

Agda 2.8.0 reflects the index inferred from matching `At (suc n)` against
`At 2` as the literal one. It reflects a written `suc zero` inside a
let instance with both constructors intact. The evaluator alone cannot
distinguish these forms.

Remember a literal predecessor only when successor inversion solves a
previously open variable over bare locals. Clear this evidence when
retracting that assignment. Require a literal solution at quotation.
For a lifted let instance, substitute its captured arguments in the saved
application after checking arity and the let head, then check conversion
before quoting its syntax. Keep declining ambiguous numeric readbacks.

Both positive and swapped negative probes agree with Agda. A core test
exercises rollback and both comparison directions. See the
[package replay](../bench/history/2026_12_19_literal_predecessors/README.md).
How should quotation recover numeric indices supplied by a type signature
when there is no inversion step?
