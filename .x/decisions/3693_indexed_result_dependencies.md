# Check for independent arguments before unfolding indexed results

In Circle.Induction the [deferred argument check](3692_deferred_call_arguments.md)
left more than 84 million steps when the argument planner reached
an equality with four inputs. To decide whether to check the target
first, it built the whole normal form of both endpoints. A diagnostic
run that instead looked for occurrences in the unfolding graph was
still running at 149.26 user seconds and 2,273,460,224 bytes peak RSS
when stopped. Reading the completed calls by name proved absence in
2,725 steps there.

For an already checked result head with at least four trailing
applications, use the same quotation as inferred let types. A closed
definition cannot introduce a fresh local variable absent from its
arguments. If the variable does occur, repeat the ordinary unfolded
test because reduction can discard an argument. Keep the existing
escape fallback and require unique inference, retained calls, no
cubical paths, no rewriting and no operand capture. The planner still
checks every argument and compares the result.

Agda 2.8.0 and the four evaluators agreed on two accepted applications,
a wrong endpoint, a function supplied for a natural number and a hole.
The focused suites passed 226 evaluation, 9 application, 19 order and
89 head cases plus the erasure and irrelevance differentials. The
incremental check passed 8,838 native tests and 477 specifications.
Equality's Parametrised.Tests and Propositional checked 280 and 236
definitions.

With one job, reference evaluation, the default budgets and
`OCAMLRUNPARAM=o=25`, the release checked all 170 definitions of
Circle.Induction in 38.66 user seconds at 1,211,580,416 bytes peak
RSS. The preceding build reached 4,746,772,480 bytes before the
monitor stopped it. Track the four-mode inventory separately.
Can downstream modules check the same proofs within budget?

See the [control measurements](../bench/history/2026_12_23_indexed_result_dependencies/README.md).
