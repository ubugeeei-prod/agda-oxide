# Qualified field operators

Compare the development executables for 81e9a119 and the
[operator lookup change](../../../decisions/0950_qualified_operator_fields.md)
on Darwin arm64. In a copy of Cubical f92da774, copy the first 130 lines
of Cubical.Algebra.AbGroup.Base to NamedAb.agda and change the module
name to NamedAb. Spell the projection at line 128 as
`AbGroupStr.-_ (snd (Group→AbGroup G +Comm)) = inv (snd G)` so both
executables check the same 71 definitions. This measures the cost on
existing syntax. The original spelling fails on the baseline.

Time fresh processes with `/usr/bin/time -lp agx check --include <root>
<root>/NamedAb.agda`. Discard one warm-up pair and alternate order for
[seven pairs](checks.csv). Compare output bytes after each pair.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 1.09 | 1.08 |
| User seconds | 1.06 | 1.05 |
| Peak RSS bytes | 166,576,128 | 166,723,584 |
| Retired instructions | 10,581,316,565 | 10,580,724,189 |

Peak RSS rose by 144 KiB. Instructions fell by 0.006%. Wall times
overlap and do not establish a speedup.
