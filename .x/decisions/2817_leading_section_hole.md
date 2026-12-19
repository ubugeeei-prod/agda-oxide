# 2817. Infer leading section holes at known function types

In `cong (H._· _) (sym (ϕ.pres· _ _))` both the section and the
homomorphism law have open arguments. When an explicit Pi is available,
use the resolved operator on the same terms as the
[trailing section](2816_section_hole.md). A wholly unknown expected type
still waits. Apply the rule to nested operands too.

The focused test checks both orientations of the distributivity proof.
Agda 2.8.0 and the checker reject interchanging the operands in each. See the
[control](../bench/history/2026_12_20_group_isomorphism_sections/README.md).
