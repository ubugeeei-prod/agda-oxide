# Package coverage at 14b8bc83

The [combined run](results.json) checked each pinned file and its imports
in a fresh Darwin arm64 development process at
`14b8bc830e0df890f59a0aef760b24d103e94596`. Each root had a 30-second
timeout and 65,536 bytes per stream. Other verification ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Change since b15d08d6 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,187 / 1,187 | [0](compare_standard_library.json) | 0 | 0 |
| Cubical v0.9 | 171 / 1,091 | [0](compare_cubical.json) | 920 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,461 successes in the [previous run](../2026_12_13_package_coverage_b15d08d6/README.md)
still pass, including three standard library modules with warnings.
All three outcome files
matched the previous run byte for byte.
The [Agda 2.8.0 importer checks](../2026_12_13_package_coverage_b15d08d6/README.md#source-checks-against-agda-280)
cover these same files. Source acceptance does not establish equivalence
of elaborated terms.

## Evaluator batches

The reference, native, cached and projection evaluators produced
identical output for each of two batches. Run `agx check --jobs 3`
with each package's include roots in results.json, the corresponding
`--eval-mode` and the accepted files in the order of the package report.

| Package | Modules | SHA-256 of stdout |
| --- | ---: | --- |
| Cubical | 171 | `8cd617ab8c1aa0fe34b1300e7694a3d5af454657218114ed2122f2322f30a1a4` |
| agda2hs | 103 | `ead71ad13abdac2967db8951ccf5756a0c70356d37cab9a2cd40b65e245a5cb0` |

The [standard library checks in four modes](../2026_12_13_package_coverage_b15d08d6/README.md#evaluator-batches)
were measured at db30e29e.

## Cubical diagnostics

Of the remaining 920 checks, 747 first stop at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
and 173 encounter [lossy unification](../../../decisions/0619_rewriting_differential.md).
Keep these verdicts distinct from the following controls.

- In the [corner-only copy](../2026_12_13_package_coverage_b15d08d6/README.md#isolated-corner-correction),
  [local projection inference](../../../decisions/1005_generated_swaps.md)
  raises the nine-module sample from eight to nine successes, matching
  Agda. In the [larger sample](../2026_12_13_generated_swaps/README.md#direct-importers)
  the same change takes acceptance from 8 to 10 of 33. The two samples overlap.
- At upstream Cubical `f92da774`, all [349 targeted modules](../2026_12_13_package_coverage_b15d08d6/README.md#separate-upstream-cubical-checks)
  again passed with byte-identical output. This does not update the
  [last full run](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction).

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49043907254)
ran 4,756 named tests. Agda double-checked all 138 safe specifications.
All four agx modes checked them with identical output (SHA-256
`ff8a102aaf569f538d9e9c940d236a23cfd5db9afef7909f3a9cab49909ac56d`).
Native refinement remains open. The [local swap test](../2026_12_13_generated_swaps/README.md#mutation-check)
caught both compiled mutations. The [instrumented run](coverage.json)
covered 38,695 of 40,121 lines and 19,934 of 22,003 outcomes across 114 implementations with zero skipped points.
