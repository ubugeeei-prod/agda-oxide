# Four more libraries

The [pinned inputs](../../../decisions/1087_library_inputs.md) add 1,439
sources and [29 checked files](new.txt). All 52 repositories passed
the fixture audit. The [initial sweep](initial.json) used ac5fce78,
the executable from cdeeb59e and five jobs. Reproduce with
`./x corpus --fixture graded_type_theory --fixture kitcat --fixture equality --fixture cubical_categorical_logic --jobs 5`.

| Library | Accepted | Rejected | Incomplete | Common blocker |
| --- | ---: | ---: | ---: | --- |
| Graded Type Theory | 12 | 460 | 0 | 422 checks stopped at the opaque block in Tools.PropositionalEquality |
| Kitcat | 0 | 360 | 0 | 129 stopped at the Markdown block in Core.Type |
| Equality | 3 | 200 | 0 | 105 stopped at the record pattern in Logical-equivalence |
| Cubical Categorical Logic | 14 | 390 | 0 | 292 stopped at the v0.9 square endpoint |

The last library's CI uses Cubical 2d159b4d. A separate check of
`Cubical/Data/Sum/More.agda` and `Cubical/Foundations/HLevels/More.agda`
with that dependency stopped at `Cubical/Data/Nat/Properties.agda`
line 34 during with-function checking. Keep the pinned results separate.

The [cumulative list](accepted.txt) contains 1,322 of 9,424 files
across 47 projects. It combines the [previous 1,292](../2026_12_13_type_theories/accepted.txt),
the 29 above and agda-unimath's `foundation/set-truncations.lagda.md`.
That original file passed with 72 definitions on cdeeb59e using
`agx check --jobs 1 --diagnostics compact` with the library's src
directory on the include path. Agda 2.8.0 also accepted it with
`--double-check --no-default-libraries`.

## Follow-up

The [current list](current.txt) contains 1,383 of 9,424 checked files.
The [inherited sort change](../../../decisions/1096_inherited_sort.md) took
Graded Type Theory from 12 to 71 of 472. The other three counts were
unchanged in this [second sweep](generalization.json). Then the
[record let change](../../../decisions/1097_record_let.md) took Equality
from three to [five of 203](record_let.json). All initial passes remained
present. These runs used the same clean fixture checkout at ac5fce78
with external binaries from ecd61df9 and the record let patch respectively.
The reports identify the binaries by SHA-256. Each used four jobs.

A control with 256 constructor pattern lets checked 1,025 definitions
with identical output across nine pairs. The median wall and user times
were 0.02 and 0.01 seconds for both. Median peak RSS rose from 19,136,512
to 19,169,280 bytes and instructions from 117,166,531.5 to 117,613,886.5.
