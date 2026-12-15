# Skip an unused accumulator on strictly ordered naturals

Cubical.Data.Fin.Arithmetic computes a product modulo 1024 in its
third private test. The evaluator can compute the remainder directly,
but also starts evaluating a recursively constructed proof of the
bound on that remainder.

Inspect a saturated three-argument call with a compound last argument.
Require a checked split on each natural, a constant constructor in the
zero/successor case and a recursive call on both predecessors in the
successor/successor case. For literal n < m this reaches the constant
case after n steps, independently of every intermediate accumulator.
Keep ordinary evaluation for all other branches and during operand
capture or rewriting. The argument still has to type check.

[StrictDescent](../../agda-oxide/semantics/core/eval/eval.agda) proves the
equation for a dependent accumulator. It assumes those two equations
and does not verify the implementation's case-tree recognizer.
[Checks and measurements](../bench/history/2026_12_13_strict_descent/README.md)
include swapped and repeated predecessor controls.
