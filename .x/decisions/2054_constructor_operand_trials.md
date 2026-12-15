# Check constructor operands during instance trials

Stdlib-classes imports both the dependent pair constructor and the
refinement constructor as `_,_`. In `Test.Decidable`, each
`(true , true)` takes its type from the equality instance. A refinement
would require an irrelevant witness where the expression supplies a Boolean.
The primitive text and postulated reflection types also cannot be the
constructor's datatype.

When postponing a direct overload, retain the candidates whose field
types are compatible with the checked datatype heads of its written
operands. Use that evidence during an instance trial that determines the
expected type. The final ordinary constructor check still receives the
original candidates and all written operands. Computed operand types
remain possible, and a trial whose head is a rigid postulate or a
primitive text type conflicts with a data constructor obligation.

Agda 2.8.0 under `--double-check` agrees on the reduced positive cases,
including one with a blocked field and one with a primitive text
candidate. It rejects alternatives with two compatible instances,
none, a still ambiguous blocked field, and an untyped constructor
with no instance constraint. The
[original root and timing samples](../bench/history/2026_12_15_constructor_operand_trials/README.md)
record the differences.
