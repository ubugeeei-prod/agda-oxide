# Flat arguments, where-block instances and three smaller gaps

Release builds on 32-vCPU testboxes, one job per process and the default step
budget. The base is `605c2488f`.

- [Check flat arguments under `--cohesion`](../../../decisions/3870_flat_arguments.md)
- [Accept documents without code and types exempt from the positivity check](../../../decisions/3871_documents_and_exempt_types.md)
- [Use the instances of a where block in its later definitions](../../../decisions/3872_where_block_instances.md)
- [Take records apart in definitions between fields](../../../decisions/3873_record_patterns_between_fields.md)

| Modules | New | What they needed |
| --- | ---: | --- |
| `modal-type-theory` in agda-unimath | 23 | flat arguments |
| `CS410`, `EmacsCheatSheet`, `Introduction` in `cs410_14` | 3 | documents without code |
| `Term/UntypedEval` in club | 1 | `NO_POSITIVITY_CHECK` |
| `Graded/Modify-box-cong-or-J` and its `Configuration` | 2 | where-block instances |
| `Graded/…/Soundness/Extended-type-theory` | 1 | the same, and record patterns between fields |
| `README/First-class-universe-levels` and `README/Opaque-definitions` in graded-type-theory | 2 | nothing: we had not checked these two `.lagda.md` files again |

In graded-type-theory, `Extended-type-theory` checks in 76 s and the two
`Modify-box-cong-or-J` modules in 60 s each, side by side.

`UntypedEval` needs its own source root, `lectures/stlc-typechecker`.

## Regressions

Every module was checked in its own process. No recorded module is lost. The binary
includes the first three changes. The fourth only reaches records that the checker
refused before, and the 17 modules below ran with all four.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini, 546 recorded | the same 545 pass as with the base |
| Cubical Categorical Logic, 93 recorded | the same 91 pass as with the base |
| Upstream Cubical `f92da774`, 1,257 files | 1,072 pass: 1,055 within 200 s, and 17 more in 128 to 172 s when 17 run at once instead of 30 |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories, 501 recorded | all pass |

The 17 modules of upstream Cubical import `HITs/FreeGroupoid/Properties`, or take as
long. Three of them, side by side with the base:

| Module | Base | New |
| --- | ---: | ---: |
| `HITs/FreeGroupoid/Properties` | 80.3 s | 79.8 s |
| `CW/Base` | 90.1 s | 88.5 s |
| `Algebra/AbGroup/Instances/FreeAbGroup` | 91.1 s | 91.3 s |

The times are user CPU seconds, from one run each.

The three exceptions in the two Cubical projects are those of the
[previous measurement](../2026_12_25_graded_type_theory_roots/README.md#regressions).
`ModesMulti` in licata-hott passes with `--rewriting`, which the corpus runner does
not give it.

## Counts

[32 modules](additions.txt) bring the [cumulative count](current.txt) of the
47 additional projects to **6,628 of 6,739** (98.35%), or 70.33% of all 9,424
files. agda-unimath reaches 3,062 of 3,071 and graded-type-theory 459 of 472. The
[52 pinned projects](projects.tsv) reach 8,601 of 12,343 (69.68%).
