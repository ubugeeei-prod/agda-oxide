# Keep the relevance of record fields named in lambda patterns

In agdarsec's Text.Parser.Combinators, the lambda at line 129
names a bound on the leftover input. It supplies that evidence to
irrelevant arguments. The previous lambda visitor refused to bind
the field before checking its uses.

Use the [aligned field binder](0776_irrelevant_record_binders.md)
to make a local projection definition. Retain the existing guard
against splitting an irrelevant field, even when the nested names
would be unused. A whole irrelevant argument still cannot be
decomposed, including when inferring a lambda's type. Keep instance
relevance and the Prop exception. Charge each lambda pattern visit
independently of the guard for a using binding.

The local definition represents a variable. The rule for
[irrelevant definitions](0471_irrelevant_definitions.md) by itself
would allow returning that variable from a dotted definition. Record
the depth of irrelevant arguments at the binding. Only a deeper
irrelevant argument can use the name directly. This distinguishes
`discard (λ (wrap p) → p)` from `discard (λ (wrap p) → erase p)`
when discard and erase take irrelevant inputs. Copy the table when
forking import state. Each entry belongs to an existing global.

For the value of a [dotted let](0957_dotted_let_values.md), allow
captured names with ids below the global count on entry. New binders
remain subject to their own modality. Restore the previous bound
before checking the rest of the let.

Agda 2.8.0 with double checking and ag2o agreed on fifteen reduced
inputs. Seven accepted cases cover constructor evidence, irrelevant
arguments at two depths, a dotted let capture and named or omitted
instance fields. Eight reject direct and aliased leaks, an enclosing
dotted definition or argument, a fresh name inside a dotted let, use
after its scope, nested splitting and an irrelevant whole argument.
The [safe model](../../agda-oxide/semantics/elab/expressions/binders.agda)
proves that the observable payload advances independently of the
evidence. The executable tests check the rejection boundaries.

[Paired CLI runs](../bench/history/2026_12_14_lambda_fields/README.md)
cover two existing successes. Four upstream roots now check, both
separately and together with two workers. Inference of a Setω binder
in Text.Parser.Monad is a separate issue.
