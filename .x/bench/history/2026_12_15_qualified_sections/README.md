# Qualified sections in Graded Type Theory

[Decision 1412](../../../decisions/1412_qualified_sections.md) · [New files](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory passes **134 of 472** modules. These ten checks
bring the [previous 3,220](../2026_12_15_record_module_visibility/current.txt)
to **3,230 of 9,424** (34.27%) including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions use the standard library only as an external dependency.
Totals per Cubical version are 3,177 with v0.9, 3,180 with 2d159b4d
and 3,228 with f92da774.

## Replay

At 23f1343c every path in the list fails on
`Definition/Typed/Decidable/Internal/Substitution/Primitive.agda:125:67`.
Agda 2.8.0 checks imports of all ten original files with the
[library setup](../2026_12_15_substitution_conversion/README.md#original-sources)
for Graded Type Theory fbe73619 and standard library 2a5a0dec.

Each file passed an individual reference check with the prototype.
The combined build on 1dff7ff2 with the constructor pattern fix also
checked 8,084 definitions per mode with identical
stdout and empty stderr. Pass the input list in order, five paths
per process, for reference, cached, native and projection evaluation.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$@"
```

## Common work

For a cost control, rename a private copy of Primitive to
`sectioncontrol` and expand just the section at line 125 to
`(λ z → z U.[ ⌜ σ ⌝ˢ _ ])`. This allows both builds to check the
complete module with identical output (558 definitions). This control
does not count towards coverage. Run the single-job reference command
with the exported source roots under `/usr/bin/time -lp` on Apple
silicon with pinned OxCaml in before, after, after, before order.

| Build | User seconds | Instructions (billions) | Max RSS (bytes) |
| --- | --- | --- | --- |
| 23f1343c | 5.45, 5.47 | 41.122, 41.085 | 603652096, 602914816 |
| Combined | 5.48, 5.62 | 41.114, 41.087 | 603226112, 603717632 |

User time rose 1.6% on average under concurrent verification. Instruction
counts differ by less than 0.01% on average. The comparison includes
the intervening EvalJIT change and the pattern fix.
