# Parse unrestricted patterns in lambda groups

An explicit unrestricted binder group in a lambda may take a pair
apart. Equality uses both `λ (@ω (x , a)) → …` and a named pair
after ordinary arguments in the same group. Parse these positions
as patterns and keep the quantity on every binding. Share the
as-pattern reader with ordinary lambda binders. Leave quantifiers,
erased groups and tactic binders on their existing paths.

Agda 2.8.0 and the checker accept both examples on ordinary domains
and report WrongQuantityInLambda for an erased pair domain. The
grammar, parser, expression, binder, instance and elaboration tests
passed. The binding tree control took slightly more user CPU while
the function universe control took less.

The two pinned inputs now reach type checking. Modality.Basics
stops at the signature of an opaque computation rule. Indexed
container algebra stops at a universe mismatch. Neither is counted.

See the [control measurements](../bench/history/2026_12_19_unrestricted_lambda_patterns/README.md).
