# Typed comparison of instance witnesses

Compare baseline `11f5c1dd5` and the
[typed comparison change](../../../decisions/2014_typed_instance_witnesses.md).
The seven [additions](additions.txt) pass reference, cached, native and
projection with default limits. Stdlib-classes reaches **84 of 98**
verified modules. Union these paths into the additional-project ledger.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run each original file
with `ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src FILE`. Agda 2.8.0 accepts the
originals in separate copies made from both revisions with
`agda --no-libraries --safe -i CLASSES -i STDLIB/src FILE`.

| File | Definitions |
| --- | ---: |
| `Class/HasMembership.agda` | 0 |
| `Class/HasMembership/Core.agda` | 14 |
| `Class/HasMembership/Instances.agda` | 7 |
| `Class/HasMembership/MapWith.agda` | 11 |
| `Class/Setoid.agda` | 0 |
| `Class/Setoid/Dec.agda` | 3 |
| `Test/HasMembership.agda` | 8 |

The baseline reports `Dec-⊥, Dec-T` in the unresolved instance
diagnostic. Those diagnostics are removed in the umbrella module,
`Class/Null.agda` and `Test/Decidable.agda`. The umbrella now reaches
a declaration syntax failure in `Test/Monoid.agda:17:9`.
`Class/Null.agda:29:18` reaches `Semigroup-∃Vec, Semigroup-×` overlap and
`Test/Decidable.agda:38:5` still cannot resolve its computed goal.

The instance suite passed 96 named cases. Agda 2.8.0 with
`--double-check` and the four evaluator modes agree on the three new
reduced controls. The production I/O audit passed.

## Equivalent checks

Compare the reference command above under `/usr/bin/time -lp` on
pinned Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses
`c528a6b8` root in place of `CLASSES` and omit `--safe`. The warmed
builds have identical output for 150 definitions in Monoid Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 4.11 | 3.96 | 306741248 | 43502295053 |
| Monoid Core | After | 4.14 | 3.98 | 307019776 | 43476457130 |
| Monoid Core | After | 4.16 | 4.04 | 307068928 | 43441038035 |
| Monoid Core | Before | 4.03 | 3.93 | 306790400 | 43436351247 |
| Domain | Before | 0.29 | 0.26 | 76398592 | 2691863030 |
| Domain | After | 0.29 | 0.26 | 76316672 | 2690263751 |
| Domain | After | 0.34 | 0.31 | 76627968 | 2709063728 |
| Domain | Before | 0.33 | 0.29 | 76496896 | 2703804568 |
| Domain | Before | 0.34 | 0.30 | 76578816 | 2701078942 |
| Domain | After | 0.37 | 0.32 | 76611584 | 2731145929 |
| Domain | After | 0.39 | 0.33 | 76382208 | 2707025090 |
| Domain | Before | 0.33 | 0.29 | 76611584 | 2710610439 |

Mean instructions fell 0.02% on Monoid Core and rose 0.28% on
Domain. Mean peak RSS rose 272 KiB and fell 36 KiB, respectively.
Other project jobs ran on the same host during the measurements.
