# Keep module parameters in a split clause

A split on a clause argument can add slots after a module's
telescope. The split does not change an earlier module parameter's
domain. Check that parameter at its own prefix as in
[3631](3631_nested_macro_contexts.md). Keep the direct slot check for
ordinary clause arguments and require the preceding variables and
the domain conversion for the module case.

Agda 2.8.0 with double checking and all four release modes agree
on successor patterns with either clause order. A shifted index
and a Boolean used at the macro's natural number goal both fail.
The parametrised and propositional suites still check 280 and
236 definitions respectively.

Equality's `List/All/Recursive.agda` gets past the calls at 493
and 510. The use at 557:43 occurs in an inferred local declaration.
Where can the macro recover that declaration's enclosing parameters?
No new coverage is recorded.
The check passed 8,818 tests and 476 safe specifications.

See the [control measurements](../bench/history/2026_12_23_split_module_contexts/README.md).
