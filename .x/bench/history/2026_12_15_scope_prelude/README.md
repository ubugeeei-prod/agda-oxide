# Scope instances and Agda Prelude replay

The [previous 3,415 paths](../2026_12_15_record_parameter_erasure/README.md)
plus [four distinct additions](additions.txt) give **3,419 of 9,424**
manifest paths across 47 projects. The union is cumulative. Reproduce it
with `LC_ALL=C sort -u` and compare against the pinned manifest.

At 64dd4cdd9 all four evaluators accept the following originals.

| Project | Module | Definitions |
| --- | --- | ---: |
| Scope e12c62a9 | Scope.Core | 53 |
| Scope e12c62a9 | Scope.Reverse | 18 |
| Agda Prelude 4230566d | Prelude.Bool.Properties | 20 |
| Agda Prelude 4230566d | Prelude.Ord.Properties | 27 |

Scope reaches **6 of 14** using the same package roots and library
settings as the previous run. See [the erased candidate fix](../../../decisions/1941_erased_candidate_arguments.md)
for the upstream result and the additional double-check discrepancy.

Agda Prelude reaches **80 of 139**. Replaying the 61 outstanding modules
at a66b4b09c found two successes. Both also passed at 072f8a16b before
the Scope instance change. Run each with `ag2o check --jobs 1
--diagnostics compact --eval-mode MODE --include ROOT/src FILE`. Agda
2.8.0 with `--no-libraries --ignore-interfaces --double-check -i ROOT/src`
accepted both files in a fresh export. These are newly verified paths.
The replay does not establish which earlier change enabled them.
