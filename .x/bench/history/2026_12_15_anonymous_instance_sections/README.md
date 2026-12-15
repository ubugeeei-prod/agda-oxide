# Anonymous instance sections

Compare baseline `5d8eebec0` with the
[section identity change](../../../decisions/1943_anonymous_instance_sections.md)
on the pinned Darwin arm64 OxCaml switch. Pinned Agda 2.8.0 accepts the
original `Class/Monoid/Instances.agda` and the other six additions in
stdlib-classes `a21d7b5e` with standard library `2a5a0dec`. Each copy was
checked with `agda --no-libraries --safe -i CLASSES -i STDLIB/src FILE`.
The optional `--double-check` mode has the distinct import failure
documented in the [Monoid Core check](../2026_12_15_telescope_instance_constraints/README.md).

Thirteen roots previously stopped at `Class/Monoid/Instances.agda:60:25`
with two anonymous `Semigroup ℕ` candidates. Seven now pass each of
`reference`, `cached`, `native`, and `projection`. This brings
stdlib-classes from 67 to **74 of 98** verified modules. Union the
[seven paths](additions.txt) into the additional-project ledger.

| File | Definitions |
| --- | ---: |
| `Class/Foldable.agda` | 0 |
| `Class/Foldable/Core.agda` | 16 |
| `Class/Foldable/Instances.agda` | 6 |
| `Class/Monoid.agda` | 0 |
| `Class/Monoid/Instances.agda` | 58 |
| `Class/PartialMonoid.agda` | 0 |
| `Class/PartialMonoid/Core.agda` | 21 |

Run `ag2o check --jobs 1 --diagnostics compact --safe --eval-mode MODE
--include CLASSES --include STDLIB/src FILE` on each path. The six reduced
controls agree with Agda 2.8.0 under `--double-check` and retain their
outcomes in all four Ag2O modes. The instance and telescope suites passed
103 named cases.

## Equivalent checks

Warm both builds once, then run the reference command under
`/usr/bin/time -lp` in the order shown. For Domain, use the PS-Lenses root
at `c528a6b8` instead of `CLASSES` and omit `--safe`. Output matches for
150 definitions in Monoid Core and 1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 3.79 | 3.66 | 306397184 | 43515311104 |
| Monoid Core | After | 4.34 | 4.14 | 307544064 | 43537259304 |
| Monoid Core | After | 3.94 | 3.81 | 305823744 | 43512738969 |
| Monoid Core | Before | 4.81 | 4.64 | 307281920 | 43514629838 |
| Domain | Before | 0.50 | 0.39 | 76480512 | 2728746790 |
| Domain | After | 0.43 | 0.36 | 76759040 | 2724577233 |
| Domain | After | 0.45 | 0.37 | 76447744 | 2712471347 |
| Domain | Before | 0.44 | 0.36 | 76578816 | 2725213033 |

Mean instructions rose 0.02% on Monoid Core and fell 0.31% on Domain.
Mean peak RSS fell 152 KiB on Monoid Core and rose 72 KiB on Domain.
