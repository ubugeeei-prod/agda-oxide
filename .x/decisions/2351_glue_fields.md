# Preserve Glue arguments when closing a transported field

In Woset Simulation, [sharing completed reads](2345_cubical_readback.md)
still left a large quotation of an equivalence. The evaluator had already
quoted the entire Glue type once, while preparing the type of a field
for transport. This cost 50,956,801 module steps in one call. It replaced
a captured partial union with syntax. The [endpoint rule](1227_glue_opening.md)
could no longer recognize the union, so the consumer started reading
the entire equivalence again.

## Decision

When a projected field has a visible Glue type with exactly six ordinary
arguments, close its type with the [bounded line builder](1380_universe_lines.md).
The type has already been evaluated at a fresh rigid level. Keep values
whose live variables lie below that level, rebind the point and rebuild
only supported dependent structure. At the next opening the existing
endpoint rule can recover the captured split, apply the forward map at
zero and select the fibre centre at one. Its checks and fallback stay
in force. No new branch selection or retained cache is needed.

Keep the charge for the enclosing levels and the original quotation of
the universe level. Use the same ordinary field quotation on an
unsupported shape, a sealed head or a failed bound. The line builder
declines operand capture, active rewriting and non-unique inference.
Its limits on depth, captures, operands and visited nodes have not
changed. Every free-level inspection still pays its own resource checks.
A closure may retain more of the original environment until the line
dies. A bound on construction work alone does not bound that graph.

The choice depends on the field in hand. It needs no observations from
earlier runs. Keep it in the ordinary evaluator, leaving EvalJIT admission
and RuntimeJIT unchanged.

## Evidence and scope

The [comparison](../bench/history/2026_12_17_glue_fields/README.md)
includes a second implementation that directly recognizes both
orientations of the quoted split. That trial fixed the final read but
still paid for constructing the expanded type. Closing the earlier field
reduced 51,541,969 steps to 576,510 between the same assignment and the
return from Glue. Applying the line builder to every cubical field saved
more work earlier in this file, but would add free-level inspections to
unrelated types. The small inputs in the scaling test already pay more
steps for the guard and reconstruction. Keep the narrower rule.

[FieldLine](../../agda-oxide/semantics/core/eval/eval_function.agda)
models pointwise reopening assuming live slots cover every read and
earlier levels are fixed. It does not verify the analysis or the OxCaml
implementation. The [field tests](../../agda-oxide/semantics/core/eval/eval_function_test.ml)
compare both endpoints and an interior variable, enforce the fuel
boundary and check sealed and marked fallbacks. The [Glue test](../../agda-oxide/semantics/core/eval/eval_glue_test.ml)
also goes through field transport with a reducing extent.

The next projected field is a path. Reading it reaches universe
composition under nested binders. Can the family preserve its captures
without expanding a whole composition or changing which constraints
the solver sees? The full Simulation check remains open.
