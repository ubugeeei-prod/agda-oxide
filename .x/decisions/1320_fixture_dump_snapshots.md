# Snapshot the lossless, semantic and AOT dumps of every owned fixture

[Decision 0179](0179_ir_snapshots.md) keeps renderer baselines beside the
renderers and names a single source fixture spanning all three
representations as future work. The project owner asked for those dumps of
the fixtures themselves under `.x/fixtures/.snap`.

`verify dump-rules` generates one Dune rule per owned fixture and dump kind
from the inventory of `.x/fixtures/owned`: every feature case and every other
owned source, including the rejected groups. Each rule runs
`ag2o dump lossless`, `dump hir` or `dump clif` with compact diagnostics and
no colour, and [`dump_test`](../fixtures/dump_test.ml) compares one record
with `.x/fixtures/.snap/<kind>/<group>/<fixture>.snap`, where the kinds are
`lossless`, `semantic` and `aot` and a group is a feature chapter or an owned
directory. A record holds the fixture path, ag2o's exit status, the dump and
any diagnostic, with the sandbox root removed from paths.

A feature case depends on the siblings it imports, as in its outcome rule.
Any other fixture depends on the sources of its own directory and below,
which it may import, and uses that directory and the owned root as include
paths, as the rejected-outcome test does. Only changed fixtures and their
importers run again.

The AOT dump lowers a top-level `main`. Most fixtures have none, so their
record keeps the backend's refusal, which still shows where native lowering
stops. Rejected fixtures keep their diagnostic in the semantic record and
their full token tree in the lossless one.

Snapshots are per fixture because some chapters' semantic dumps together
exceed the 1 MiB snapshot limit. The 4,176 snapshots hold about 8.6 MB of
lossless, 5.9 MB of semantic and 0.26 MB of AOT records. Review changes with
the snapshot runner: run the dump alias with `AGX_SNAP_DIR` set to
`.tools/snap`, then `x snap review` and `x snap accept PATH`.

## Open questions

The semantic dumps repeat the builtin modules each fixture imports. A dump
restricted to the fixture's own declarations would shrink the semantic
baselines and make reviews shorter.
