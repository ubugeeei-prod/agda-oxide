# 2196. Check erased modules and infer interval domains

A module quantity belongs to its declaration. The parser records it
and the elaborator enters an erased position for both modules and
aliases. Mark the parsed quantity and ordinary parameter quantities
during warning analysis. Keep the scope and export checks for aliases.
Quantities in unrelated patterns can still trigger a refusal.

For a written hole in a Pi domain, Cubical Agda allows the interval
just as for an omitted domain. Reuse the existing delayed sort check
for both IUniv and LevelUniv. The written annotation still shares one
domain across its binder group. An unsolved domain retains its checking
obligation after inspecting the codomain.

These independent changes move Mini Univalence from its erased module
at line 13 through the interval domain at line 14 to an overloaded
application at line 69. The whole file remains uncounted. Repeated
module quantities are still a parser limitation. See the
[controls and costs](../bench/history/2026_12_16_cubical_domains/README.md).
