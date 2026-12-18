# Resolve trailing section holes from the qualified opening

A qualified operator such as `G.⟦ zero ⟧_⊢_®_` can select a notation
whose remaining delimiters are invisible outside G. Permit a final
empty piece when classifying the joined suffix. After a qualified
opening, match that trailing hole by the expected part at its exact
position. Unqualified operators still require candidate membership.

Agda 2.8.0 with double checking and the native tests accept the
section and reject swapped parts. A parser test checks that the same
invisible parts cannot complete an unqualified head. NonCumulative's
ascribed Soundness/LogRel module now checks 148 definitions.

See the [control measurements](../bench/history/2026_12_18_qualified_section_tail/README.md).
