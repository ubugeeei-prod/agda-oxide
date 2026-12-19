# 2770. Rank method levels under two additional binders

In Structures.FinSet an eliminator for nested pairs searches for
a method under a type and a natural number. The method index still
belongs to the outer context. A trial can also leave two reflexive
equations for the carrier's level between the method and carrier joins.

Extend the [slot comparison](2711_nested_method_slots.md) to a second
consecutive innermost slot. Keep the strictly decreasing common prefix.
Also pass over unguarded identical rigid variables before comparing
the final carrier equation. These checks only enable overlap ranking.
No equation is removed and the chosen instance must solve its premises.

A reduced nested map needs the overlapping map method rather than
the generic pair eliminator. Agda 2.8.0 and the checker both accept
the method, reject it without the overlap annotation and reject a
natural number where the returned type belongs. See the
[control](../bench/history/2026_12_19_nested_method_joins/README.md).
