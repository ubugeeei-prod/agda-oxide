# 2167. Keep module aliases local to a parameter telescope

Kitcat's representable module binds two private module aliases inside
a let in its telescope. Both applications need preceding parameters.
Accept module aliases, including private blocks of aliases, through
the existing local declaration checker. Carry the resulting scope into
later binders and the body. The aliases add no module argument and are
absent from the enclosing exports.

Agda 2.8.0 with double checking and all four modes accepted plain and
private aliases. Both rejected leakage through the containing module,
leakage at file scope, an argument in the wrong universe, a missing
module and a bad body. The native suite also instantiates the enclosing
module and checks its result by reflexivity.

[Fixture verification](../bench/history/2026_12_16_transport_and_notation/README.md)
includes the alias use and three dependents alongside
[inline scope](2161_inline_constructor_views.md),
[record parameters](2162_named_field_binders.md),
[transport displays](2165_transport_displays.md) and
[universe primitives](2166_universe_primitives.md).
