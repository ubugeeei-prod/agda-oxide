# 2762. Dependent sections with proof macros

In a section such as `rec hlevel! $ₜ²_`, the missing operand is a
local with a type supplied by the expected function. Check this local
before the independent function argument when that argument contains
a direct macro call. This gives the macro the carrier of the pair even
when the result depends on both projections. Retain the ordinary result
comparison, the macro's full check and the explicit binder guards.

Agda 2.8.0 and the release checker accept the reduced uncurrying example
at Nat and reject a Bool endomorphism at the same site. Eleven native
suites passed. The local definition back in Data.Quotient.Set.Properties
now checks. The enclosing isomorphism still encounters a withheld
reflection, so the file remains outside coverage. See the
[control](../bench/history/2026_12_19_section_macro_inputs/README.md).
