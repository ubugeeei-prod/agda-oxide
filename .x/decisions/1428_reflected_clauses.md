# Check reflected pattern lambdas against a known function type

Decode an unapplied pattern lambda with the clause reader shared with
defineFun. Compile the ordinary clauses against the known function type
in the original context. Captured variables keep their indices.
Check coverage immediately and reject postponed definitions. Retain
metavariables for the surrounding declaration to solve through unify.
Do not generate definitions under catchTC.

The reduced suite contains five positive examples including an ambient
Boolean recovered through reflected variable zero, reverse unification
and an overlapping clause warning. Seven negative controls include a
wrong endpoint, an unknown body, missing coverage, wrong branch type,
incorrect Boolean result and an unbound variable. Agda 2.8.0 with
--double-check and all four evaluators agreed on acceptance. The
metaprogramming suite passed 58 named cases and a differential check.
Full-module verification and the separate double-check limitation are
recorded in the [benchmark](../bench/history/2026_12_15_reflected_clauses/README.md).
