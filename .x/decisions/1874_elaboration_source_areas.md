# Elaboration source areas

Place the elaborator's 419 sources in the ten directories listed in the
[elaboration guide](../../agda-oxide/semantics/elab/README.md). Keep each
library's implementation, Agda specifications, and tests together. The 80
imports between local Agda specifications resolve within their own area, so
each proof continues to use its own directory and the shared proof prelude.

Dune's [`include_subdirs unqualified`](https://dune.readthedocs.io/en/stable/reference/dune/include_subdirs.html)
lets the root stanzas keep their explicit module lists and the existing 40
public libraries. The 52 test executables still build in the elaboration
root, where the replay tool looks for them. Each installed Agda specification
has an explicit destination at its previous basename, preserving all 108
install entries.

The proof controls use the relocated paths when reading specifications and
their siblings. The upstream oracle stages those inputs under their module
basenames. Conformance uses the physical paths, the retained session audit
follows `scope/session_entities.ml`, and replay tests inspect the sources in
their recursive Dune dependency set. The strict line check and benchmark
targets use recursive inventories or the original library names. Archived
measurements retain the paths at their recorded revisions.

All 118 moved specifications pass Agda 2.8.0 with `--double-check` and each
of ag2o's reference, cached, native, and projection evaluators. The upstream
oracle accepts the six proof originals and rejects all 16 mutations. The
native elaboration and verification suites pass, and the replay suite passes
with stale formatted sources still present in the incremental build. All
nine relocated conformance entries and the 108 emitted install paths were
checked against their original expectations.
