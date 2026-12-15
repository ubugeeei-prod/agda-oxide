# Make transport reduction follow the type of the line

The original [transport reducer](../../agda-oxide/semantics/core/eval/eval_transport.ml)
handled the endpoint, the family, the type of its line and the shape
of the base in one 198-line definition. Among 392 top-level value bindings
in the production evaluator, it tied for the deepest nest of `match`,
`if` and `try` expressions at six. Including `let` expressions increased
the depth to 18, the largest of the tied definitions. These counts use
the pinned compiler's parsed expressions and follow local bindings
without following calls.

Keep the endpoint first. An extent of one returns the base with any
remaining arguments before forcing the family. Otherwise check whether
the family can open. Match the type of the opened line and the remaining
arguments together. This makes the two function rules and the distinction
between unapplied Glue and an applied path visible in one place.

Keep path projection, constructor transport, box eligibility and uniform
Glue in named operations. Force operands in the original order. Preserve
the original source for constructor transport, the projected family for
box transport and the specific reason a reduction is stuck. The box
recognizer uses the [four-argument view](1617_four_argument_view.md)
after consuming the declared binders. A global head is required.

The entry now spans 15 lines. The deepest decision in it and its extracted
operations is two levels, or nine counting sequential bindings. The
[measurements](../bench/history/2026_12_15_transport_decisions/README.md)
cover CPU time, allocation, exact application arity and the binder limit.
Keep the flatter dispatch for readability. Both series measured higher
median paired CPU time, with unchanged allocation and less than 0.05%
change in median paired instruction count on the repeat.
