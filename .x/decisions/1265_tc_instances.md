# Resolve the instance selecting a TC operation

At 84dbc21c, standard-library-meta's `Tactic.Assumption` stopped at
37:17 with a withheld reflection diagnostic. The macro had requested
its context. An unresolved `TCOptions` instance then blocked the
conditional selecting the next action. No context inspection was
needed to make that choice.

Use `Heads.force_indexed_type` when dispatching a TC operation outside
a solution trial. It forces the head, asks the existing instance queue
about the particular relevant blocker and charges a step for each
successful retry. Search uses the saved scope and the usual non-final
candidate rules. Ambiguous and ordinary unsolved blockers still fail.
Keep ordinary forcing inside trials, including speculative `catchTC`
branches. There is no provision to retain an instance term for
termination checking across a rollback. Supporting such a blocked
branch remains open.

Agda 2.8.0 with `--safe --double-check` and the four Ag2O evaluators
checked the [local proof](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
that the selected branch supplies the specified numeral for any input.
This tests the macro on a concrete instance. The proof does not model
the instance search algorithm. The executable cases also check recovery
from a failed assignment, reject the opposite result, reject missing and
ambiguous instances and keep an unrelated hole unsolved.

The [measurements](../bench/history/2026_12_14_tc_instances/README.md)
record equal-output costs and the remaining package failures.
