# Delay a recursive result passed to a local step

In TypeTopology's EffectfulForcing.MFPSAndVariations.Internal,
the step of a natural recursor interprets a System T expression.
Its body reads the recursive result to extend an environment,
but the interpreted term can still ignore that entry. A syntactic
test for an unused binder cannot see this. Evaluating the result
before the step spent the default budget at 275:17 on the
constant function returning 1,000.

In the successor clause of a completed five-argument recursor,
keep the recursive call with its original level, carrier, step,
base and literal predecessor. Pass that pending value to the
local lambda. When the step uses the result the existing reducer
checks the generation and applies the same definition. No value
stands in for a missing argument. Both ordinary and demand-driven
calls go through this leaf. Delaying only in the latter moved
the limit to 327:13, since forcing a pending call can reach the
ordinary leaf.

Require a matching demand plan and tree, the same recursive
head and step, unique inference and retained calls. Exclude
sealed definitions, level results, capture, rewriting, paths
and line or endpoint reads. The four-mode test checks the
indirect discard, the zero branch, a returned recursive result,
a successor that forces it and the incomplete prefix fallback.
Evaluation and unification passed 228 and 428 cases.

The incremental check passed 9,842 native tests and 479 specifications.
Equality's Parametrised.Tests and Propositional checked 280 and 236
definitions.

With one job, reference evaluation and `OCAMLRUNPARAM=o=25`,
the previous build exhausted the default budget in 29.17 user
seconds at 106,348,544 bytes peak RSS. The new release checked
all 65 definitions in 1.37 user seconds at 105,562,112 bytes peak RSS.
Track coverage separately.
Which importing roots also finish?

See the [control measurements](../bench/history/2026_12_23_deferred_recursive_step/README.md).
