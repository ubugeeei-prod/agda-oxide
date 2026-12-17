# Defer recursive constants under a constructor

In agda-core, fuel = More {{fuel}} uses an explicit TERMINATING pragma.
The projection candidate flag kept the evaluator from postponing the
tail. Evaluating a finite observation then entered the same constant
until the depth limit. A constant with no arguments has no receiver
and a direct recursive occurrence precludes projection inference.

Extend [the constructor field exclusion](2416_recursive_fields.md) to
the exact shape of a nullary definition applying one constructor to
itself. Keep all termination decisions, normal demand checks and
resource limits. A bare self call still follows the existing path.

Agda 2.8.0 with --double-check and the native regression accept a
one-step observation, reject a different result and require the
termination check without the pragma. TestEtaRecordsUnit now checks in
all four modes. The three other agda-core tests still stop at a limit.
See the [control measurements](../bench/history/2026_12_18_recursive_constants/README.md).
