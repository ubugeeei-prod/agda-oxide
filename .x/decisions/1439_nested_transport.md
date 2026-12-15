# Check parameterized squares and transport nested constructor payloads

Resolve an overloaded carrier under both coordinates of a square.
For a parameterized boundary, accept earlier constructors from the
same datatype with matching arity and a bounded coordinate expression.
Check the corners through the existing signature rules. Keep the
remaining matching, endpoint and positivity checks.

A unary constructor can have a non-indexed datatype as payload.
Instantiate its own sort to find the payload universe. Only move
it on a constant family, a captured path or a reversed coordinate.
A bare eta-contracted application must stay neutral. The first
prototype reduced that example incorrectly. The new regression
exercises the neutral case. Disable the shortcut in operand capture
and under rewriting.

Agda 2.8.0 --double-check and the four Ag2O evaluators agreed on
eight controls including three accepted examples and five rejections.
The negative set covers a changed interval join, missing square,
wrong boundary, unchanged projected value and bare eta transport.
[Original modules and cost](../bench/history/2026_12_15_nested_transport/README.md)
cover the James construction.
