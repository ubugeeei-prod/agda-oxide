# Miller normalization by evaluation

The [previous 2,655 paths](../2026_12_14_library_loop_spaces/current.txt)
and [one new check](additions.tsv) bring the cumulative lower bound to
[2,656 of 9,424 files](current.txt) (28.18%) across 47 projects.
Miller now has 16 of 35 files checked.

Miller’s `Syntax.NbE` checks 348 definitions. The
[earlier probe](../2026_12_14_library_probes/probes.tsv) stopped at
162:32 on a mixed projection clause. Its importer
`Syntax.NbE.Properties` still stops at 156:18 when checking whether
the constructor `zero` applies.

## Selection and outcomes

The [probe log](probes.tsv) records 100 distinct paths in 26 projects,
including 99 earlier rejections and one newly eligible importer.
We skipped previous timeouts and the files in the
[graphs](../2026_12_14_library_graphs/probes.tsv) and
[loop spaces](../2026_12_14_library_loop_spaces/probes.tsv) probes.
Each round selected up to nine paths whose known local imports had
passed, preferring new importers and previous failures that blocked
other files. We stopped at the 100-file limit.

One check succeeded and 99 were rejected. No checks exhausted a
resource limit or timed out. Only an exit status of zero with the
expected original path and definition count qualifies for inclusion.
These cumulative checks do not establish upstream Agda acceptance.

## Replay

We used ag2o767 at `492f615b`, executable SHA-256
`69ae979869366afb60e000eb712461b399a45b0a9333ecfd18704380cfad7fbc`.
The sampled projects were clean at the revisions in the
[fixture manifest](../../../fixtures/manifest.json). Miller was at
`fbc1f6f120b352521062558ca974c12afeb4bd30`.

For each path, run `ag2o check --jobs 1 --diagnostics compact` with
one `--include` option per manifest include directory in order and
then the path. Each invocation used reference evaluation, default
checking limits and a 90-second timeout. Up to three processes ran at
once. The newly checked file used the following command.

```sh
ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/miller \
  --include .x/fixtures/git/standard_library/src \
  .x/fixtures/git/miller/Syntax/NbE.agda
```
