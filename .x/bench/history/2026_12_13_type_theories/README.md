# Three type theory projects

The [43 additional projects](../../../fixtures/README.md#project-coverage)
now have [at least 1,292 accepted paths](accepted.txt) out of 7,985
(16.18%). The [original 40](../2026_12_13_level_sums/projects.md)
contribute 1,196 of 7,647 and the [new pins](../../../decisions/1080_type_theory_projects.md)
contribute 96 of 338. Each acceptance includes checking imports.
The cumulative total combines runs at different revisions.

## New pins

Run `./x corpus --fixture logrel_mltt --fixture system_f_omega --fixture mech_type_theories --jobs 6`.
The [initial sweep](initial.json) used four jobs and the compiler from
77db561e with the new manifest staged on 0b63e249. The
[current sweep](current.json) used the same manifest with six jobs and
the two elaboration changes on 92ce5a34. The snapshots record the base
revision, working tree flag, executable digest and per-file report digests.
All 338 paths returned a verdict in both sweeps. All 53 initial successes
still pass.

| Project | Initial | Current | Coverage |
| --- | ---: | ---: | ---: |
| logrel-mltt | 11 | 19 / 94 | 20.21% |
| System Fω | 17 | 17 / 17 | 100% |
| Mechanizations of Type Theories | 25 | 60 / 227 | 26.43% |

[Inherited indices](../../../decisions/1081_inherited_indices.md) unblock
Definition.Untyped. The 75 remaining failures reach an unsolved implicit
argument in Definition.Untyped.Properties at line 446.
[Projected indices](../../../decisions/1082_projected_indices.md) unblock
LibNonEmpty. Remaining failures include context concatenation in the
statics modules and termination checks for logical relations. The shared
standard library is v2.4. Mechanizations specifies v2.3 upstream.

Core, elaboration, mixfix and feature tests passed. Agda 2.8.0 with
`--double-check` and agx checked generalization.agda and indices.agda
(126 and 351 definitions in agx).

## Existing pins

The [ten additional agda-unimath paths](unimath.txt) account for 217
definitions. Replay them with two jobs, reference evaluation, compact
diagnostics and the project's src directory as the include root. The
previous [1,186 accepted files](../2026_12_13_record_operators/README.md#additional-projects)
remain in the cumulative list. Agda 2.8.0 double-checked all 530
agda-unimath imports. Follow the [importer procedure](../2026_12_13_truncated_types/projects.md#cross-checks-with-agda-280)
using Accepted415 and the order in accepted.txt. The importer SHA-256
is `a5c5083eb970f6a3be2900e07a1a9f465d054ad51115cf4bdcd68992da67d52e`.

## Equal-output control

The [eight alternating pairs](pairs.csv) after warmup follow the
[record composition procedure](../2026_12_13_record_composition/README.md#equal-output-control).
HITs.FiniteMultiset.Properties and HITs.S2.Base agreed on 52 and 4
definitions in each invocation. Other checks ran concurrently.

| Median | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 77db561e | 1.265 | 1.070 | 130,899,968 | 7,645,474,749 |
| Both changes | 1.205 | 1.035 | 130,973,696 | 7,644,083,736 |

Peak RSS rose by 73,728 bytes. The instruction counts differ by 0.02%.
The timing differences under contention do not establish a speedup.

## Replays at 7df1f301

Agda 2.8.0 also checked every accepted path from the three new
projects by importing the accepted modules in file order, one root
per project. Use the manifest include paths and `--no-libraries`.
Indexed matching in standard library dependencies produces warnings.
This corroborates acceptance for 19, 17 and 60 modules respectively.

The standard library reference run reproduced all 1,187 results
including warnings. agda2hs and Cubical v0.9 replayed all 103 and
171 previously accepted files respectively in reference, native,
cached and projection modes.

### Targeted mutations

Run `./x mutate --timeout 5 agda-oxide/semantics/elab/indices.ml agda-oxide/semantics/elab/indices_test.ml`.
The new single-field example both puts the solved variable at the
first flexible slot and uses the smallest nonempty record. Agda 2.8.0
with double checking agreed on the positive and negative controls.

| Suite | Compiled | Killed | Survived | Timed out |
| --- | ---: | ---: | ---: | ---: |
| 7df1f301 | 547 | 298 | 249 | 0 |
| With the single-field test | 547 | 300 | 247 | 0 |

The two newly detected changes set the field count threshold to one
and exclude the first flexible slot. The 247 survivors still need individual review.
