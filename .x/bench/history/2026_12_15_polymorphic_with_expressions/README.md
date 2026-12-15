# Polymorphic with-expressions

The [preceding change](../2026_12_15_irrelevant_field_patterns/README.md)
moved PS-Lenses `Domain/QList.agda` to an unresolved hidden argument
at 161:93. This [change](../../../decisions/1553_polymorphic_with_expressions.md)
preserves the proof's hidden binder and reaches 215:48, where the
operator `[_,_]` is selected in the constructor pattern. The
[PS-Lenses replay](../2026_12_15_operator_copattern_operands/README.md)
gives 20 of 23 checked modules in every mode. The other 22 results
are byte-for-byte identical to the preceding run. The original
`QList` passed Agda 2.8.0 on the pinned source.

The [PLFA replay](../2026_12_15_empty_implicit_witnesses/README.md)
still checks all 26 modules in all four modes with byte-for-byte
identical output.

## Common checks

Compare baseline `f91a575be` and this change with the pinned OxCaml
compiler on Apple silicon. Run each reference-mode command once to
warm the executable, then use `/usr/bin/time -lp` in before, after,
after, before order. Both builds report byte-for-byte identical
results for `Domain.agda` in the PS-Lenses replay and
`plfa/part3/Soundness.lagda.md` in the PLFA replay.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Domain | Before | 0.27 | 0.23 | 77512704 | 2559387860 |
| Domain | After | 0.37 | 0.32 | 77840384 | 2546758573 |
| Domain | After | 0.37 | 0.32 | 77627392 | 2559980278 |
| Domain | Before | 0.38 | 0.33 | 78069760 | 2560304391 |
| Soundness | Before | 0.69 | 0.59 | 111427584 | 4197502898 |
| Soundness | After | 0.62 | 0.55 | 111394816 | 4176396200 |
| Soundness | After | 0.62 | 0.55 | 110952448 | 4208864964 |
| Soundness | Before | 0.69 | 0.60 | 111312896 | 4180609210 |

Mean retired instructions changed by less than 0.3% and peak RSS
changed by less than 0.4% on both workloads. Elapsed samples include
concurrent verification.
