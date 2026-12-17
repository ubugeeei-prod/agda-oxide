# Keep the part of a field closure that its body and levels can read

After [closing Glue fields](2351_glue_fields.md), the next expensive
read in Woset Simulation appeared to be a path into a universe. The
first path itself returned after 11 steps. Roughly 3,600 steps later,
closing a field of a dependent pair started expanding a nested universe
composition. Keeping the pair exposed a dependent function with 63
environment cells. Its domain in turn contained a lambda with 62.
The [line builder](1380_universe_lines.md) declined both at 40.

## Decision

Use the existing line builder for a visible path with four applications,
a fully applied visible record with parameters, and a function whose
domain is such a record. Share the record test with projected transport.
There are still at most 20 applications in a line and 32 in the existing
family recognizer. Neither test forces an operand. Keep the original
quotation of the level and the charge for the surrounding context.

For a dependent lambda or Pi that exceeds 40 cells, compute a bounded
slot mask. The body is under one binder. Both open universe levels are
outside that binder. In the first large Pi the body reads slot 6, the
domain level reads 7 and 8, and the codomain level reads 10. Retain the
first 11 cells in their original order. Keeping the holes preserves the
indices without renaming any term. The Pi domain is a separate value,
abstracted at the length of the retained prefix. An unused suffix can
be discarded even when it contains a fresh variable.

Short environments stay on the existing path. Each slot walk visits
at most 64 syntax nodes. Tactics, unknown masks and any required slot
past the limit decline the shortened representation. The original
limits on depth, captures and work still apply. The free-level check
runs first and can still inspect the full environment. An independent
capture can still retain a large graph. This bounds the rebuilding work
and gives no general bound on the size of that graph.

This choice uses the current value, context and syntax. It belongs in
ordinary evaluation. EvalJIT and RuntimeJIT do not change.

## Evidence and remaining work

The [measurements](../bench/history/2026_12_17_transport_prefix/README.md)
separate direct path savings from the record and nested closure change.
The latter gets through the large read. The former also saves work
earlier in the module. Small trees cost more to close and the three
completed controls have small instruction increases.

[PiPrefix](../../agda-oxide/semantics/core/eval/eval_function.agda)
proves equality for the two levels and the body at any fixed argument,
assuming their read bounds. It does not prove the syntax analysis or
its implementation. The [closure tests](../../agda-oxide/semantics/core/eval/eval_function_test.ml)
exercise binder depths, live slots 39 and 40, unknown masks and tactics.
The [field tests](../../agda-oxide/semantics/core/eval/eval_fields_test.ml)
reopen lines at the endpoints and a fresh point, including a lambda
inside a record domain.

Simulation still has not completed. At 560 million steps the number of
postponed equations reached 2,147,112. How much of the work is repeated
*before* conversion descends into these equations? Operand identities
alone match few recent pairs. Sharing a comparison which emits work
would also have to preserve the obligations and their checking contexts.
No constraint is dropped here.
