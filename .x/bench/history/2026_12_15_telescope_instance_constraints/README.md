# Instance constraints in generalized telescopes

The [previous 3,409 paths](../2026_12_15_delayed_postfix_projections/README.md)
and [one addition](additions.txt) yield **3,410 of 9,424** across the 47
additional projects. Stdlib-classes reaches **67 of 98**. Add the path to
the previous union before running `LC_ALL=C sort -u`.

Compare baseline `3bc928bbb` and the [telescope retry change](../../../decisions/1913_telescope_instance_constraints.md)
on the pinned Darwin arm64 OxCaml switch. The reference, cached, native,
and projection evaluators now check 150 definitions in `Class/Monoid/Core.agda`
from stdlib-classes `a21d7b5e`, using standard library `2a5a0dec`. The
baseline fails at 26:43 when it searches for the semigroup in the second
instance parameter. The polymorphic witness and both negative controls
agree with Agda 2.8.0 in all four modes.

Check the original with `ag2o check --jobs 1 --safe --diagnostics compact
--eval-mode MODE --include CLASSES --include STDLIB/src
CLASSES/Class/Monoid/Core.agda`. The replay of 32 previously uncounted
stdlib-classes modules found one new acceptance. Downstream Monoid imports
encounter a separate ambiguity at `Class/Monoid/Instances.agda:60:25`.

Agda 2.8.0 accepts the original in copies of both pinned projects with
`agda --no-libraries --safe -i CLASSES -i STDLIB/src
CLASSES/Class/Monoid/Core.agda`. With `--double-check`, Agda reports
`HidingMismatch` in the imported `Class/Setoid/Instances.agda:16:61` while
checking `Setoid-Maybe`. The reduced telescope and both negative controls
were also checked with `--double-check`. The three focused native suites
passed 141 named cases.

## Equivalent checks

Use `/usr/bin/time -lp` with the reference evaluator and warm each build
once before timing. `Class/Semigroup/Core.agda` uses the same arguments as
Monoid Core. The `Domain.agda` check uses the PS-Lenses root at `c528a6b8`
and the same stdlib `src` as include directories and omits `--safe`.
Output matches across builds for 152 definitions in Semigroup Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Semigroup Core | Before | 3.62 | 3.52 | 305856512 | 43399076933 |
| Semigroup Core | After | 3.62 | 3.53 | 305823744 | 43391768454 |
| Semigroup Core | After | 3.61 | 3.50 | 305774592 | 43390869428 |
| Semigroup Core | Before | 3.62 | 3.53 | 305823744 | 43390944786 |
| Domain | Before | 0.26 | 0.23 | 76382208 | 2713195885 |
| Domain | After | 0.26 | 0.24 | 76349440 | 2692364788 |
| Domain | After | 0.25 | 0.23 | 76234752 | 2708703566 |
| Domain | Before | 0.26 | 0.23 | 76365824 | 2691388910 |

Mean retired instructions fell 0.01% on Semigroup Core and 0.07% on Domain.
Mean peak RSS fell 40 KiB and 80 KiB, respectively.
