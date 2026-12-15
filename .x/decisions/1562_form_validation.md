# Collect independent form errors in field order

The playground's JSON parser reports failure with `Maybe`. The loan log
stops at the first impossible event. A print form has three independent
fields, so the user can fix every problem in one pass. Append
[Form validation](../../web/playground/examples/11_effects_and_io/form_validation.agda)
as 11.05 in Effects and I/O. All 112 existing menu entries keep their
titles, paths and numbers.

A failed check carries a first problem and a list of remaining problems.
A successful job has paper and ink selections and stores the number of
copies beyond the first. The `collect` proof shows how applying a checked
function combines the problems of both operands. The form uses that law
three times to account for every field in order. The `completed` proof
covers every choice of paper, ink and positive copy count.

Agda 2.8.0 with `--no-libraries` and all four Ag2O evaluator modes accepted
the safe module. Each Ag2O run used the playground's 1,000,000-step limit.
Both checkers rejected four changes in separate copies. Dropping later
errors or reversing the order of concatenation broke `collect`. Reporting
missing ink as missing paper broke `all-fields`. Adding an extra copy
broke `completed`.

JavaScript and Wasm agreed with the evaluator on the three errors of the
empty form, the two remaining after selecting ink and a complete job for
three colour copies on A4. No Wasm call trapped. The native example
checks, catalogue tests and desktop and mobile browser tests passed.
