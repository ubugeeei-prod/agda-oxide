# Captured parameters of instance projections

Compare baseline `9a4cbf633` and the
[instance projection change](../../../decisions/2044_instance_projection_captures.md).
The original `Class/Group.agda` checks 49 definitions in reference,
cached, native and projection modes with default limits. Count the
[one additional path](additions.txt) in the additional-project ledger.
With the previous 93 verified roots, this brings stdlib-classes to
**94 of 98**.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run
`ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src CLASSES/Class/Group.agda`.
The baseline fails at `75:46` with `G !=< Set`. Agda 2.8.0 accepts the
original in separate copies made from both revisions with
`agda --no-libraries --safe -i CLASSES -i STDLIB/src CLASSES/Class/Group.agda`.

The original umbrella module now reaches an unresolved instance in
`Test/Decidable.agda:38:5`. The 39 applied-module cases, the module
system differential and the production I/O audit passed. Agda 2.8.0
with `--double-check` and the four evaluator modes agree on the two
reduced acceptances and the explicit-carrier rejection.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses `c528a6b8`
root in place of `CLASSES` and omit `--safe`. The warmed baseline and
candidate have identical output for 150 definitions in Monoid Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 4.72 | 4.42 | 307380224 | 43572989502 |
| Monoid Core | After | 4.60 | 4.45 | 306020352 | 43511305216 |
| Monoid Core | After | 4.56 | 4.40 | 306429952 | 43500289984 |
| Monoid Core | Before | 5.01 | 4.43 | 305725440 | 43579529497 |
| Domain | Before | 0.88 | 0.34 | 76562432 | 2721851201 |
| Domain | After | 0.68 | 0.37 | 76546048 | 2717870620 |
| Domain | After | 0.53 | 0.37 | 76808192 | 2716546176 |
| Domain | Before | 0.37 | 0.33 | 76251136 | 2717274617 |
| Domain | Before | 0.37 | 0.33 | 76546048 | 2694430460 |
| Domain | After | 0.35 | 0.30 | 76480512 | 2703496546 |
| Domain | After | 0.28 | 0.25 | 76431360 | 2704848380 |
| Domain | Before | 0.36 | 0.32 | 76578816 | 2695604323 |

Mean instructions fell 0.16% on Monoid Core and rose 0.13% on
Domain. Mean peak RSS fell 320 KiB and rose 80 KiB, respectively.
Other project jobs ran on the same host during the measurements.
