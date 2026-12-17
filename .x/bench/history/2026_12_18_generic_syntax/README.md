# Checking generic-syntax against Agda 2.8.0

All 60 tracked Agda files under `src/` produced the same acceptance
decision in Agda and all four Ag2O modes. Only `src/Stdlib.agda` passes.
It already appears in the [cumulative ledger](../2026_12_18_type_topology_magma/current.txt).
Keep all 60 files in the denominator. The [per-file results](results.tsv)
separate acceptance from the first error reported for a rejected root.

| Agda first error | Ag2O first error | Files |
| --- | --- | ---: |
| SafeFlagPragma | SafeFlagPragma | 34 |
| ConstructorDoesNotFitInData | ConstructorDoesNotFitInData | 3 |
| ConstructorDoesNotFitInData | SafeFlagPragma | 20 |
| InfectiveImport | InfectiveImport | 2 |

The sized types pragma conflicts with safe mode. Two modules import
`Size` without enabling sized types. Agda also rejects the constructor
`z` at `src/Data/Var.agda:31` because its argument lives in a larger
universe. Twenty roots report different first errors. The table groups
Ag2O's constructor universe diagnostic under the upstream error name.
The results establish agreement on acceptance only.

## Replay

Use the [manifest](../../../fixtures/manifest.json) revisions
`d8d217acee9d` for generic-syntax and `2a5a0dec0a3c` for the standard
library. The inputs in the Agda export matched the checkout byte for byte.
Each row used a fresh process. Agda could reuse compiled interfaces.

* From the exported package, run Agda 2.8.0 with
  `--no-default-libraries -l standard-library -i src`, an explicit library
  file selecting the pinned standard library and the package-relative
  path. The additional `--double-check` sweep gave the same first errors.
* From the repository root, use the release build at `4b285a1d1` with
  `ag2o check --jobs 1 --eval-mode MODE --diagnostics compact`, both
  manifest include paths and the listed file. Reference, cached, native
  and projection modes agreed on the first diagnostic and exit status.
