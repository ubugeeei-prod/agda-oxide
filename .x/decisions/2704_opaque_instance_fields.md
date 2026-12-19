# 2704. Opaque instance fields

Inline translation checks the head of a solved macro before deciding
whether an inline non-eta constructor needs copatterns. A method of
a sealed global stays a projection even under substitution. Recognize
that neutral head for a solved alias, including a blocker on the sealed
definition itself. Keep other blockers and computed record constructors
on the conservative path.

Agda 2.8.0 and the checker accept equality with the projected field
and reject equality with its opaque implementation. The existing
transparent inline record refusal still passes. See the
[control](../bench/history/2026_12_19_opaque_instance_fields/README.md).
