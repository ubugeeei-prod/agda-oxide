# Carry SAT evidence through the SMT solver

[The standalone SMT lesson](../../web/playground/examples/14_solvers_and_optimization/smt_solver.agda)
combines a propositional solver, a theory of equality with uninterpreted
functions and a blocking-clause loop. Keeping the model and refutation
proofs in this file lets a reader check the complete example offline.

A clause simplified under a literal now gives either a proof that the
literal satisfies the clause or a residual clause with two maps. One
extends a model of the residual clause. The other restricts a model of
the original clause in which the chosen literal holds. The maps compose
over the formula. This replaces repeated traversals to find, strip and
justify a literal.

The DPLL search first looks for an empty clause, then a forced literal,
then branches on the first literal of the first clause. The continuation
for a failed branch receives a refutation. A forced choice yields an
immediate contradiction. An unforced choice tries the other polarity.
Exhausting the fuel passes through to `unknown`. The theory solver,
blocking clauses, fixed-point argument and examples remain in place.

Before and after the change, six local controls checked backtracking to
the opposite polarity, rejection of both branches, zero fuel, one step
of fuel, an empty clause after a unit clause, and unit propagation in a
single step. Both versions passed Agda 2.8.0 and all four Ag2O modes.
The revised lesson checked offline in Chromium and retained all nine
values in the JavaScript and Wasm snapshot with zero traps.
