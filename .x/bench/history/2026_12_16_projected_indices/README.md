# Projected operations in an index

[Decision 2104](../../../decisions/2104_projected_indices.md) covers the
change to index unification. Use the TypeTopology pin and include path
from [the earlier replay](../../../decisions/1930_type_topology_substitution.md).
The base is 7250f5f9 on macOS with OxCaml 5.4.0+ox. SHA-256 prefixes are
`3afd91bb2e52` before and `9962321a2c46` after.

## Original input

Check `deprecated/StructureIdentityPrinciple.lagda` with
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include "$root"`
and the absolute path to the file under the fixture's source directory.
The original base fails on `refl` at 653:18. The change checks 178
definitions with identical summaries and no diagnostics in every mode.
Agda 2.8.0 also checks this root.

| Mode | Wall seconds | User seconds | Maximum RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 1.14 | 0.74 | 84230144 |
| cached | 0.86 | 0.71 | 84475904 |
| native | 0.95 | 0.72 | 84590592 |
| projection | 1.01 | 0.75 | 85147648 |

## Equal-output control

Copy the same source to `Control.lagda`, name its top-level module
`Control` and replace `λ {A' m (refl , refl) → refl}` on line 653 by
`λ {A' (op , e) (refl , refl) → refl}`. This gives the solver the two
fields separately. Both builds check the same 178 definitions and all
twelve outputs agree byte for byte.

Run the reference command above under `/usr/bin/time -lp` in three ABBA
blocks, with A the base and B the change. The [samples](samples.tsv)
give median user time 0.725 s in both builds. Median peak RSS increased
from 84,279,296 to 84,426,752 bytes and median retired instructions from
5,208,923,420 to 5,209,132,373.5. These single-machine observations under
concurrent load establish no speedup.
