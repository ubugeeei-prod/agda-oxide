# Pointwise monotonicity of curried maps

[Decision 1400](../../../decisions/1400_pointwise_law.md) adds
`Categories/Category/Instance/Properties/Posets.agda` to the
[previous 459 paths](../2026_12_14_extensive_setoids/categories.txt).
The [cumulative count](categories.txt) is **460 of 502 (91.63%)**. The other 459 paths
are inherited. No module in the pinned project imports this file.

Compare revision `32a613bd` with the application planner change on
Apple Silicon using OxCaml 5.4.0+ox, agda-categories `02be9337`
and standard library `2a5a0dec`. Start a fresh checker with the default
limits for each sample. A monitor sampled resident memory every 200 ms.
The external memory and time guards did not fire.

```sh
c=.x/fixtures/git/agda_categories/src
s=.x/fixtures/git/standard_library/src
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$c" --include "$s" "$c/Categories/Category/Instance/Properties/Posets.agda"
```

The baseline fails at 231:18. With the change, each evaluator checks
128 definitions in the unmodified source.

| Mode | Wall seconds | Largest RSS sample in KiB |
| --- | ---: | ---: |
| reference | 9.373 | 2003904 |
| cached | 9.293 | 2015360 |
| native | 9.471 | 2015072 |
| projection | 10.030 | 2081072 |

## Equal-output control

Use a separate copy named `posets_explicit.agda` with module name
`_` and replace `mkPosetHomo _ _` at line 227 with
`mkPosetHomo C (A ⇨ B)`. Run three pairs in reference mode, reversing
the order in the middle pair. All six runs produce identical output
for 128 definitions.

| Build | Wall seconds | Largest RSS samples in KiB |
| --- | --- | --- |
| Baseline | 9.390, 9.550, 10.520 | 2257296, 2232480, 2247824 |
| Changed | 9.056, 9.276, 11.580 | 2231248, 2223280, 2247536 |

The changed checker took 1.060 seconds longer in the third pair.
The variation on the shared host precludes a speed claim.

## Differential cases

For each [reduced law](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
compare Agda 2.8.0 with `--no-libraries --double-check` against all
four evaluator modes. All accept both `λ p → h p` and
`λ p {i} → h p {i}`. They reject a proof fixed at `true`, an extra
argument to that proof and an unsolved body. The baseline rejected both
positive cases. In a separate probe replacing the earlier map `f` by
`λ x i → f x i`, Agda accepts and both checker builds still reject the
second binder of the map.
