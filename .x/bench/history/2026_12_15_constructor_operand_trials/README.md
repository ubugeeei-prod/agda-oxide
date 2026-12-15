# Instance trials use checked constructor operand types

Compare baseline `28434c186` and the
[constructor operand evidence change](../../../decisions/2054_constructor_operand_trials.md).
The original `Test/Decidable.agda` checks 30 definitions in reference,
cached, native and projection modes with default limits. Count the
[one additional path](additions.txt) in the additional-project ledger.
With the previous 94 verified roots, stdlib-classes reaches **95 of 98**.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run
`ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src CLASSES/Test/Decidable.agda`.
The baseline cannot resolve the computed `T (isYes …)` instance at
`38:5`. Agda 2.8.0 accepts the original in separate copies of both
revisions with `agda --no-libraries --safe -i CLASSES -i STDLIB/src
CLASSES/Test/Decidable.agda`. The umbrella advances to an unresolved
`Measurable` instance at `Test/Measurable.agda:20:3`.

Pinned Agda 2.8.0 under `--double-check` and the four evaluator modes agree
on three reduced acceptances and four rejections. The 179 focused
named cases, their differential checks and the production I/O audit
passed.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses `c528a6b8`
root in place of `CLASSES` and omit `--safe`. The warmed baseline and
candidate have identical output for 150 definitions in Monoid Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 3.96 | 3.72 | 305922048 | 43631389809 |
| Monoid Core | After | 4.00 | 3.74 | 303775744 | 43667881007 |
| Monoid Core | After | 3.90 | 3.69 | 305987584 | 43627551946 |
| Monoid Core | Before | 3.83 | 3.63 | 305922048 | 43593046932 |
| Domain | Before | 0.28 | 0.24 | 76152832 | 2729913545 |
| Domain | After | 0.31 | 0.26 | 76234752 | 2735293330 |
| Domain | After | 0.34 | 0.27 | 76546048 | 2750608580 |
| Domain | Before | 0.35 | 0.26 | 76333056 | 2761813224 |
| Domain | Before | 0.30 | 0.26 | 76201984 | 2720625900 |
| Domain | After | 0.29 | 0.25 | 76169216 | 2731678385 |
| Domain | After | 0.29 | 0.25 | 76218368 | 2743182092 |
| Domain | Before | 0.30 | 0.26 | 76136448 | 2713652609 |

Mean instructions rose 0.08% on Monoid Core and rose 0.32% on
Domain. Mean peak RSS fell 1016 KiB and rose 84 KiB, respectively.
Other project jobs ran on the same host during the measurements.
