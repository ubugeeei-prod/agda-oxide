# Final pattern lambdas constrain instance arguments

Compare baseline `55fa3e4a1` and the
[final pattern lambda change](../../../decisions/2024_final_pattern_lambdas.md).
The six [additions](additions.txt) pass reference, cached, native and
projection checking with default limits. Alongside the previous 85
verified roots, stdlib-classes reaches **91 of 98**. Union these paths
into the additional-project ledger.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run each original file
in its own process with `ag2o check --jobs 1 --safe --diagnostics compact
--eval-mode MODE --include CLASSES --include STDLIB/src FILE`. The
baseline stops at `Class/HasOrder/Instances.agda:17:19` with an unresolved
`DecEq` instance. Pinned Agda 2.8.0 accepts the originals in separate
copies of both revisions with
`agda --no-libraries --safe -i CLASSES -i STDLIB/src FILE`.

| File | Definitions |
| --- | ---: |
| `Class/HasOrder.agda` | 0 |
| `Class/HasOrder/Instances.agda` | 17 |
| `Class/MonotonePredicate.agda` | 0 |
| `Class/MonotonePredicate/Core.agda` | 40 |
| `Test/Allable.agda` | 4 |
| `Test/Anyable.agda` | 3 |

The focused suites passed 441 named cases plus the differential tests,
and the production I/O audit passed. Both implementations checked the
same positive controls and rejected the wrong and unresolved choices.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses `c528a6b8`
root in place of `CLASSES` and omit `--safe`. The warmed baseline and
candidate have identical output for 150 definitions in Monoid Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 7.70 | 6.03 | 306610176 | 43635316286 |
| Monoid Core | After | 7.55 | 5.94 | 306806784 | 43647691991 |
| Monoid Core | After | 6.56 | 5.95 | 306855936 | 43624836968 |
| Monoid Core | Before | 5.60 | 5.12 | 306806784 | 43600421002 |
| Domain | Before | 0.36 | 0.32 | 76283904 | 2706193434 |
| Domain | After | 0.38 | 0.31 | 76644352 | 2723800249 |
| Domain | After | 0.35 | 0.31 | 76349440 | 2700088910 |
| Domain | Before | 0.41 | 0.35 | 76611584 | 2711573101 |
| Domain | Before | 0.43 | 0.37 | 76627968 | 2719874747 |
| Domain | After | 0.44 | 0.37 | 76644352 | 2706807207 |
| Domain | After | 0.39 | 0.34 | 76382208 | 2727121665 |
| Domain | Before | 0.38 | 0.34 | 76480512 | 2697179105 |

Mean instructions rose 0.04% on Monoid Core and rose 0.21% on
Domain. Mean peak RSS rose 120 KiB and rose 4 KiB, respectively.
Other project jobs ran on the same host during the measurements.
