# Teach proof by reflection with truth tables

The playground's decidable logic example interprets propositions whose
atoms already have truth values. Append [Truth tables as proofs](../../web/playground/examples/04_logic_and_proof/truth_tables.agda)
to Logic and proof to show how a computation can establish a law for
arbitrary inputs.

The arity determines the type of a curried Boolean function. The checker
compares two such functions, and a successful comparison yields a proof
of pointwise equality. The converse proof uses the two cases of a Boolean
to show that the checker accepts every pair that agrees. Equal functions
need a comparison on every row, so the worked example uses three inputs
and eight rows. A single row exposes a misplaced switch.

Agda 2.8.0 checked the safe module without libraries. All four Ag2O modes
accepted it under the browser's 1,000,000-step budget. In scratch copies,
comparing the faulty function broke the closed proof of acceptance, and
treating false and true as equal broke the general reflection proof.
Both checkers rejected each change.

The JavaScript and Wasm fixtures agreed with the evaluator on both the
successful and the unsuccessful comparison, with no Wasm traps. The
native playground checks, catalogue tests and browser tests passed,
including the menu test that checks each module in the Wasm worker.
