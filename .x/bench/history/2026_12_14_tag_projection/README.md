# A with-function over the first field of a pair

[Decision 1267](../../../decisions/1267_tag_projection.md) · [Checked files](checked.txt) · [Additions](additions.txt)

## Library versions

Check each of the 404 original Agda files in
[Cubical Categorical Logic](https://github.com/um-catlab/cubical-categorical-logic/tree/add2d472778c51a4b16d781a1ab71c4fae0550a1)
with `ag2o check --jobs 1 --diagnostics compact --include "$ROOT" --include "$DEP" "$FILE"`.
Keep each library's own flags. Set ROOT to the fixture directory and
DEP to a clean export of the indicated Cubical revision.

| Dependency | Before projection | After projection |
| --- | ---: | ---: |
| Manifest v0.9 (`b150186d`) | 14 previously recorded | 14 |
| Project CI [2d159b4d](https://github.com/agda/cubical/tree/2d159b4d0155e98c037cff05330733ed5bbd2f71) | 9 | 17 |

With the CI pin, 394 files originally stopped in Nat.Properties at
34:1 and TestEverything requires a generated Cubical.Everything module.
Nat.Properties now checks all 92 definitions. The [square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
in Equiv.Properties at 195:74 still blocks 386 files. The same 17
successes produced identical output and no diagnostics as a batch in
the four evaluation modes. Only three of them are new to the cumulative
inventory. Agda 2.8.0 accepted those three in a clean project copy
with both library files registered and `--no-default-libraries -i .`.

## Controls

[Reduced cases](cases.csv) compare Agda 2.8.0 with `--double-check`
and Ag2O before and after projection in reference, native, cached and
projection modes. A zero status means acceptance. Start with the
[abstraction test](../../../../agda-oxide/semantics/elab/clauses/abstraction_test.ml)
under `--safe --cubical`. The original tag, reversed branch order and
a call to flip in the true branch now check. Matching a variable,
naming evidence, using the input directly or exposing a dependent
result still checks. Both implementations reject an incorrect dot,
a false equation, missing coverage, a proof used as a Boolean, swapped
output, an invalid witness and a pair used as a Boolean.

## Cost on equal results

On Darwin arm64 and OxCaml 5.4.0+ox compare the combined build with
the same build before the auxiliary change. Run `/usr/bin/time -lp`
with the check command above using the CI dependency, varying order
on each pair. Prelude passes the dependency's Foundations/Prelude and
Data/Bool/Base in one process (106 and 19 definitions). Batch keeps
pack and flip once and defines 128 numbered copies of choose without
law (258 definitions). Output matched within each pair. Exclude pair
zero from the [seven-pair medians](samples.csv).

| Input | Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Prelude | before | 0.09 | 0.08 | 28475392 | 760270640 |
| Prelude | after | 0.09 | 0.08 | 28917760 | 760258677 |
| Batch | before | 0.02 | 0.01 | 18923520 | 179451358 |
| Batch | after | 0.02 | 0 | 17842176 | 165943578 |

The repeated case used 7.53% fewer instructions. Prelude peak RSS
grew by 432 KiB. Wall time was unchanged at 10 ms resolution.
