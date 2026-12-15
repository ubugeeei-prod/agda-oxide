# Erased cubical path declarations

[Decision 2140](../../../decisions/2140_erased_cubical_lines.md)

Use Kitcat `c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` with the original
`kitcat.agda-lib`. Agda 2.8.0 checked each file from the export root
using `agda --no-default-libraries --double-check src/FILE`. Run
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include src src/FILE`
with default budgets. Reference, cached, native and projection all
agreed at `a9d0face`. At `692071b0` all four files failed on the path
constructor.

| File under src | Definitions |
| --- | ---: |
| HData/Circle/Type.lagda.md | 3 |
| HData/Pushout/Type.lagda.md | 4 |
| HData/Join/Type.lagda.md | 4 |
| Core/Data/Trunc/Type.lagda.md | 3 |

For the [erasure tests](../../../../agda-oxide/semantics/elab/datatypes/datatype_erasure_test.ml),
use `agda --double-check --no-libraries` on each case with the supplied
options and a matching module declaration. All four modes agreed with
Agda on the live interval, erased alias, erased boundary and field
endpoints. They rejected an erased coordinate or constructor escaping
to a live term, an erased point in a live boundary, the wrong target,
a negative occurrence and an oversized universe. Agda accepted the
square, which Ag2O still reports as unsupported. The native suites
passed 89 datatype, 4 positivity, 132 elaborator and 47 clause cases,
plus two positivity, one interval and one coverage differential.

## Equal results

Use OxCaml 5.4.0+ox and fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference FILE`.
The erased cubical workload used `--safe --erased-cubical --erasure` and
500 declarations `data DN : Set where` with points `liveN : DN` and
`@0 deadN : DN`. The full cubical workload used `--safe --cubical --erasure`,
`open import Agda.Builtin.Cubical.Path using (_≡_)` and 320 declarations
`data DN : Set where` with `ptN : DN` and `edgeN : ptN ≡ ptN`. Number
each workload from zero. Both builds reported 1,500 and 960 definitions.

| Workload | Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| points | 692071b0 | 0.02 | 0.01 | 21168128 | 117434174 |
| points | a9d0face | 0.02 | 0.01 | 21118976 | 119791991 |
| points | a9d0face | 0.02 | 0.01 | 21086208 | 120047446 |
| points | 692071b0 | 0.02 | 0.01 | 21118976 | 115953333 |
| lines | 692071b0 | 0.01 | 0.01 | 21184512 | 118505611 |
| lines | a9d0face | 0.01 | 0.01 | 21200896 | 118208729 |
| lines | a9d0face | 0.02 | 0.01 | 21184512 | 118617838 |
| lines | 692071b0 | 0.01 | 0.01 | 21184512 | 117984855 |

Mean retired instructions increased 2.76% on points, where the checker
now maintains local constructor scope, and 0.14% on full cubical lines.
Mean peak RSS changed by less than 0.2% on both workloads.
