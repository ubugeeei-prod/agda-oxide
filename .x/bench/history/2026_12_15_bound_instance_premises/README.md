# Instance premises under bound type parameters

Compare baseline `711422e1c` and the
[bound instance premise change](../../../decisions/2064_bound_instance_premises.md).
The original `Test/Measurable.agda` checks eight definitions in
reference, cached, native and projection modes with default limits.
Count the [additional path](additions.txt) in the additional-project
ledger. With the previous 95 verified roots, stdlib-classes reaches
**96 of 98**.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run
`ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src CLASSES/Test/Measurable.agda`.
The baseline cannot resolve the `Measurable` instance at `20:3`.
Agda 2.8.0 accepts the original in separate copies of both revisions
with `agda --no-libraries --safe -i CLASSES -i STDLIB/src
CLASSES/Test/Measurable.agda`.

The umbrella advances to the `Semigroup` instance in
`Class/Null.agda:29:18`. The instance and generalization suites passed
138 named cases plus the generalization differential, and the production
I/O audit passed. Ordinary pinned Agda and all four evaluation modes
agree on two reduced acceptances, a missing instance and two compatible
instances. The reduced explicit-carrier proof also passes Agda's
`--double-check`. With a generalized carrier, `--double-check`
reports `ConstructorDoesNotTargetGivenType` despite ordinary acceptance.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. Use `Class/Monoid/Core.agda` for the first workload.
For `Domain.agda`, use the PS-Lenses `c528a6b8` root in place of
`CLASSES` and omit `--safe`. The warmed baseline and candidate have
identical output for 150 definitions in Monoid Core and 1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 4.01 | 3.85 | 306872320 | 43542595353 |
| Monoid Core | After | 3.85 | 3.69 | 305987584 | 43555314231 |
| Monoid Core | After | 3.97 | 3.78 | 306036736 | 43557633958 |
| Monoid Core | Before | 4.21 | 4.01 | 307298304 | 43547120267 |
| Domain | Before | 0.33 | 0.29 | 76267520 | 2721967283 |
| Domain | After | 0.27 | 0.24 | 76120064 | 2710933988 |
| Domain | After | 0.27 | 0.25 | 76136448 | 2691027826 |
| Domain | Before | 0.30 | 0.28 | 76120064 | 2705780720 |
| Domain | Before | 0.30 | 0.27 | 76234752 | 2720941144 |
| Domain | After | 0.28 | 0.25 | 76251136 | 2693657714 |
| Domain | After | 0.29 | 0.26 | 76218368 | 2702927332 |
| Domain | Before | 0.30 | 0.27 | 76513280 | 2721304309 |

Mean instructions rose 0.03% on Monoid Core and fell 0.66% on
Domain. Mean peak RSS fell 1048 KiB and fell 100 KiB, respectively.
Other project jobs ran on the same host during the measurements.
