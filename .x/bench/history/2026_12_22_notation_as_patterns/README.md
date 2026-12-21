# Bind an as-pattern in a syntax declaration

At `cf1324e61`, Locales.Sierpinski.Patch failed at 75:25
because the binder of ∃! was neither a single name nor a
parenthesized pattern. The new release checked all 588
definitions in each evaluator. Reference took 16.85 s wall
and 16.60 s user CPU with 457,211,904 bytes peak RSS.
Agda 2.8.0 checked the same file in 5.03 s wall with
previously checked imports.

Six small examples agreed with Agda 2.8.0 using
`--double-check`. A pair binder and a variable alias
passed. The wrong projection, an escaped name, a pair
pattern over Nat and an ill-typed use of a shadowed
name failed. The regression also checks that a field
name does not escape. Lint, 2,521 named cases and
30 module system HIR comparisons passed.

The [ABBA controls](controls.tsv) compare releases
`tt405n` and `tt406n` using reference evaluation, one job,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
All outputs matched.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.750 | 1.745 | −0.10% | +376,832 |
| Function-universe | 3.255 | 3.260 | +0.001% | +229,376 |
| Bases | 2.770 | 2.770 | −0.03% | 0 |
