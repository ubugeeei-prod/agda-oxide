# Inference across a record's methods

Compare baseline `86799601f` and the
[record method inference change](../../../decisions/2034_record_method_inference.md).
The original `Class/SeparationAlgebra.agda` checks 24 definitions in
reference, cached, native and projection modes with default limits.
Count the [one additional path](additions.txt) in the additional-project
ledger. With the previous 91 verified roots, this brings stdlib-classes
to **92 of 98**.

Use stdlib-classes `a21d7b5e` and standard library `2a5a0dec`. With their
checked-out paths set as `CLASSES` and `STDLIB`, run
`ag2o check --jobs 1 --safe --diagnostics compact --eval-mode MODE
--include CLASSES --include STDLIB/src CLASSES/Class/SeparationAlgebra.agda`.
The baseline reports an unsolved metavariable at `38:14`.
Agda 2.8.0 accepts the original in separate copies of both revisions
with `agda --no-libraries --safe -i CLASSES -i STDLIB/src
CLASSES/Class/SeparationAlgebra.agda`.

Agda 2.8.0 under `--double-check` and the four evaluator modes agree
on two reduced acceptances and three rejections. The focused records,
datatypes and declarations suites passed 186 named cases plus their
differential tests. The production I/O audit passed.

## Equivalent checks

Run the reference command above under `/usr/bin/time -lp` on pinned
Darwin arm64 OxCaml. For `Domain.agda`, use the PS-Lenses `c528a6b8`
root in place of `CLASSES` and omit `--safe`. The warmed baseline and
candidate have identical output for 150 definitions in Monoid Core and
1,581 in Domain.

| File | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Monoid Core | Before | 6.90 | 5.59 | 306610176 | 43545815849 |
| Monoid Core | After | 4.31 | 4.17 | 307281920 | 43437458942 |
| Monoid Core | After | 4.44 | 4.27 | 306184192 | 43484486499 |
| Monoid Core | Before | 5.65 | 5.34 | 307429376 | 43541406676 |
| Domain | Before | 0.43 | 0.36 | 76562432 | 2721746508 |
| Domain | After | 0.44 | 0.37 | 76627968 | 2702521083 |
| Domain | After | 0.43 | 0.37 | 76398592 | 2723828818 |
| Domain | Before | 0.48 | 0.38 | 76660736 | 2706051463 |
| Domain | Before | 0.45 | 0.37 | 76414976 | 2708844622 |
| Domain | After | 0.50 | 0.39 | 76660736 | 2715966191 |
| Domain | After | 0.61 | 0.38 | 76726272 | 2720710917 |
| Domain | Before | 0.65 | 0.38 | 76840960 | 2725010819 |

Mean instructions fell 0.19% on Monoid Core and rose 0.01% on
Domain. Mean peak RSS fell 280 KiB and fell 16 KiB, respectively.
Other project jobs ran on the same host during the measurements.
