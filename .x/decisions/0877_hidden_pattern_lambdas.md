# Resume pattern lambda checking after a written implicit

After [universe transport](0871_universe_transport.md) and
[nested lambdas](0872_partial_application_lambdas.md), Cubical v0.9
`Data.Bool.Properties` line 386 still stopped on the second pattern of
the first lambda in `DecΠBool`. The named argument to `isDecBiimpl`
caused the remaining application to run in source order. Its result
`Dec (∀ b → A b)` already supplies the missing function type.

When a written implicit before a pattern lambda would end operand
planning, run the usual application checker for that one argument.
It handles skipped binders, names and modalities. Resume planning
on the instantiated telescope so the result can type the lambda
before splitting its patterns.

Agda 2.8.0 and agx accept the safe list example in `heads_test.ml`
and reject a bad clause body and an unknown hidden name. All four
agx evaluators now check the unchanged 133-definition Bool properties
module. The re-exporting `Cubical.Data.Bool` module also checks in
reference mode. See [paired measurements](../bench/history/2026_12_12_hidden_pattern_lambdas/README.md).
