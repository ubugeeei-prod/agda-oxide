# 2742. Infer list indices before generalized instance search

A signature can mention both membership of x in xs and the fibre of
`xs !_` at x. Holding the section until its input type becomes known
freezes two independent element types. The equivalent lambda and
prefix application already identify the element types in time.

During generalization with pending instances, check a trailing section
of a global operator immediately when only ordinary implicit binders
precede the first explicit operand. Keep waiting on an unknown domain
for instance actions, ambiguous names and leading sections. Preserve
the [composed action tests](2712_composed_sections.md).

Agda 2.8.0 and Ag2O accept the dependent lookup and reject replacing
the result type by Nat with a missing membership instance. The
expression and instance suites pass 164 and 156 cases respectively.
Whether a broader policy can cover actions remains open. See the
[package evidence](../bench/history/2026_12_19_cubical_mini_list_membership/README.md).
