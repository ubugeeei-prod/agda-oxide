# Package coverage at 2febab2e

The [combined run](results.json) started a fresh development checker
for each root including its imports, on Darwin arm64 at
`2febab2e34243c81c1287dc0b0d74e5642a52704`. Each check had a 30-second timeout
and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 63c373f2 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 158 / 1,091 | [+3](compare_cubical.json) | 933 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,445 successes in the [previous run](../2026_12_13_package_coverage_63c373f2/README.md)
still pass. The combined total rose to 1,448. Three standard library
modules passed with warnings. All 1,187 standard library outcomes
matched 63c373f2 byte for byte. The same command at 837f6332,
before the projected readback optimization, produced byte-identical
outcome files for all three packages, including diagnostics. The four modes also agreed on the
103 agda2hs roots in a batch with the same include paths and three
workers (SHA-256 `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0`).

## Cubical gains

The [closed cell change](../../../decisions/0982_closed_cells.md)
checks constant faces at fresh interval coordinates. For a local
constructor split it can also infer the missing domain from a use.
See the [paired measurements](../2026_12_13_closed_cells/README.md).

| Module | Definitions | Newly checked behavior |
| --- | ---: | --- |
| HITs.S3.Base | 10 | Permute the coordinates of a cube with six constant faces |
| HITs.S3 | 0 | Re-export the implementation |
| HITs.Delooping.Two.Base | 9 | Match a square with a constant side in a local helper |

For reference, native, cached and projection, run
`agx check --jobs 3 --include <cubical> --eval-mode <mode>` on the
158 accepted files in source path order. The output matched the input
list and was identical across all four modes (SHA-256
`80bf4eab1033107869ea1ab299ce7b7a58ac6b046c7c3aff617308a1df8ede9b`).

Among the remaining 933 rejections, 746 first reach the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
The other 14 stop at 10 distinct file and line pairs.

## Source checks against Agda 2.8.0

Agda accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
It also accepted one importer of all 158 successes in
[cubical.json](cubical.json). Follow the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted80 (SHA-256
`803b46f43d3e9b5497fa825d493dd5a7ecf6440596c098bf8535b79cd989994b`).

Agda double-checked the reduced cube and square. The [limitations of internal checks on dependencies](../2026_12_13_package_coverage_8dc89982/README.md#source-checks-against-agda-280)
remain. Source acceptance does not establish equivalence of elaborated terms.

## Focused mutation check

Build and run `datatypes_test.exe` after each single change to
the implementation at 19567b9d. The [tests](../../../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
originally detected two of three mutants. All 56 tests passed with
the final suite on the unmodified checker.

| Mutation | Result |
| --- | --- |
| Skip the last coordinate in Clauses by taking the tail of `List.rev coordinates` | Accepted a wrong cube face |
| Change the full cubical guard in Definitions.pending_telescope to require cubical mode off | Rejected the local square helper |
| Pass the left endpoint instead of the generic path application to the recursive call in Datatypes.constant_face | Reported a positivity error instead of an unsupported constructor |

The third change only affected the diagnostic on the added test.
Agda accepts that cube, whose two inner edges are loops with identical
endpoints. The checker still lacks support for this case. Separately,
all four agx modes and Agda rejected each of six independent changes
to the faces of the S3 example.

## Separate upstream Cubical checks

The [last full run at f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. Take the [334 roots checked at 63c373f2](../2026_12_13_package_coverage_63c373f2/README.md#separate-upstream-cubical-checks)
and the three new modules above. Sort their upstream paths and run
`agx check --include <root> --jobs 3`. All 337 passed at 2febab2e.
Agda also accepted an importer of those 337 modules, in the same
order with module name Accepted80 (SHA-256
`8bf58d31592fc9e856a0b5f432bce14889b78945e62479fab6d7f12e366573ec`).
This targeted run leaves the earlier full-run count unchanged.
The [Algebra.AbGroup.Base check](../2026_12_13_package_coverage_eac6ee15/README.md#separate-upstream-cubical-checks)
exhausted its budget and is outside this subset.

## Verification

The [initial CI run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49030160939)
caught a stale snapshot. The map from the torus to two circles
now checks. The inverse still stops at the nested split on line 30.
Only the three diagnostic locations in the snapshot changed in
19567b9d. The [combined run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49030635893)
also includes [sharing in projected transport](../../../decisions/0983_projected_reads.md).
CI ran 4,728 named cases. Agda double-checked all 138 safe specifications.
All four agx modes returned identical output for the same sources
(SHA-256 `078497cb6c6be4d37716bbc21cbdf850f0d5982896fb0fd754515dc5b48bf365`).
Native refinement remains open.
The [instrumented run](coverage.json) at 2febab2e covered 38,312 of 39,742 lines and 19,635 of 21,689 outcomes
across 114 implementations with no skipped points.
