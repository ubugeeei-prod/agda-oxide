# Record field constraints on parameters

Compare baseline `12a57be19` and the
[record field constraint change](../../../decisions/1972_record_field_parameter_constraints.md).
The three [additions](additions.txt) independently pass reference, cached,
native, and projection checking with default limits. Stdlib-classes
reaches **77 of 98** verified modules. Union these paths into the
additional-project ledger.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run each original file
with `ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src FILE`. The baseline stops in
`Class/CommutativeMonoid/Core.agda:13:27` while checking the relation field.
Pinned Agda 2.8.0 accepts the originals in copies made from both revisions
with `agda --no-libraries --safe -i CLASSES -i STDLIB/src FILE`.

| File | Definitions |
| --- | ---: |
| `Class/CommutativeMonoid.agda` | 0 |
| `Class/CommutativeMonoid/Core.agda` | 18 |
| `Class/CommutativeMonoid/Instances.agda` | 2 |

The focused records, datatype, and telescope suites passed 135 named
cases. The checker still rejects `Issue4786c.agda` with `VariableIsErased`.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses `c528a6b8`
root instead of `CLASSES` and omit `--safe`. Before each series, warm
both builds and compare the outputs. They match for 150 definitions in
Monoid Core and 1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 6.93 | 5.67 | 306593792 | 43722497964 |
| Monoid Core | After | 5.88 | 5.46 | 307806208 | 43611888280 |
| Monoid Core | After | 7.02 | 5.78 | 307249152 | 43672066524 |
| Monoid Core | Before | 6.18 | 5.64 | 306397184 | 43665585248 |
| Domain | Before | 0.75 | 0.39 | 76693504 | 2716639923 |
| Domain | After | 0.56 | 0.38 | 76759040 | 2725659537 |
| Domain | After | 0.54 | 0.38 | 76808192 | 2736926676 |
| Domain | Before | 0.49 | 0.37 | 76660736 | 2703814193 |
| Domain | Before | 0.40 | 0.35 | 76365824 | 2726561541 |
| Domain | After | 0.43 | 0.36 | 76726272 | 2703473071 |
| Domain | After | 0.36 | 0.32 | 76644352 | 2724702809 |
| Domain | Before | 0.40 | 0.36 | 76693504 | 2714214792 |
| Domain | Before | 0.43 | 0.37 | 76906496 | 2711384608 |
| Domain | After | 0.46 | 0.37 | 76906496 | 2730091853 |
| Domain | After | 0.42 | 0.36 | 76922880 | 2708629423 |
| Domain | Before | 0.43 | 0.37 | 76742656 | 2731327540 |

Mean instructions fell 0.12% on Monoid Core and rose 0.16% across both
Domain series. Mean peak RSS increased 1,008 KiB and 115 KiB, respectively.
Other project jobs ran on the same host during the measurements.
