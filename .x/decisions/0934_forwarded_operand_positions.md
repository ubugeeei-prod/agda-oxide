# Capture forwarded macro operands by argument position

The [quotation example](../bench/history/2026_12_13_package_coverage_3ba9b5af/README.md)
requires the source of a macro argument after evaluation. A named
helper can pass a variable to the quotation operation. For a simple
leaf, pair the source spine in reverse call order with the fresh
binding cells. Preserve the [binding ownership](0921_case_argument_bindings.md)
of the callee.

[OperandCapture](../../agda-oxide/semantics/core/eval/eval.agda) proves
that pairing after binding produces the same cells as tagging each
source with its value before binding. Successful alignment requires
equal lengths. Applying the existing `CurriedProjection.supplied`
lemma then selects the original source at the de Bruijn index equal
to the number of arguments following it.

In `f 4 (id 4)`, indices 1 and 0 select distinct syntax. Even with the
entire source list, a selector given only the chosen value would have
to return both expressions on the same input. The proof rules this out.

Agda 2.8.0 with safe mode and double checking and all four safe agx
evaluation modes checked the specification. It assumes a complete
simple call and treats each operand with its lexical environment as
one source. It does not verify physical cell freshness, cache retention,
rebasing under binders or reflection of the recovered syntax.
