# Check sections of opened operations before their paths

`cong (_⋆ g) (invr _)` left the hidden objects of `invr` unsolved. Since
`bb38af040` a section [waits for its argument type](2584_pair_sections.md),
because instance search may need it. Here nothing else supplies the type:
the path waits for the section.

An operation opened from a record needs no instance when its operands are
explicit after the captured parameters and ordinary implicit arguments.
Check such a section at once against a function type, on either side.
[Decision 2876](2876_opened_sections.md) did this for lossy inference and
operands without implicit arguments. Operations with instance arguments and
sections against an unknown type wait as before.

This restores `Additive/Properties`, `Additive`, `Additive/Quotient`,
`EilenbergMoore` and `Monoidal/Cartesian` in Cubical `f92da774`.
