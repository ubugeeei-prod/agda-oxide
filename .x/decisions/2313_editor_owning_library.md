# 2313. Apply the owning `.agda-lib` file in the language server

Owner report, 2026-12-16: every module of the Cubical library failed in
the editor at its first path type, while `ag2o check` accepted it. The
owner is about to use the VS Code extension on real projects.

## Root cause

`ag2o check` finds the `.agda-lib` file that owns each module
([0526](0526_library_files.md),
[0548](0548_library_option_order.md)), applies its `flags:`
before the module's `OPTIONS` pragmas and searches its `include:`
directories and those of its `depend:` libraries. That resolution lived in
the private `agda-oxide/bin/cli_check.ml`. The language server's loader
(`agda-oxide/lsp/document_imports.ml`) loaded every module with
`Check.No_library` and searched only the module root and `--include`, so
`--cubical`, `--guardedness` and the rest never reached an editor check.

## Decision

- Move the resolution, unchanged, into the library
  `agx-semantics.owning_library` (`agda-oxide/semantics/check/owning_library.ml`).
  It takes the directory listing, library file and subdirectory reads as
  callbacks whose errors are text, and memoizes them for one check, as the
  CLI did. `ag2o check` and `ag2o lsp` both call `Owning_library.resolve`;
  there is no second copy of the rules.
- `Cli_io.library_files` adapts the root's typed reads to those callbacks
  for both commands, so the library file size limit, error texts and
  directory listing bounds are the same.
- `Lsp.files` gains `libraries : Owning_library.files option`. With it, the
  editor loader gives the document its owning library, each import its own,
  and searches the library include directories before `--include`, exactly
  as `Cli_check.with_parsed_source` does. Every editor check path uses it:
  diagnostics and error recovery, goals and the infoview, interaction
  commands, proof search and code actions, and fills. `None` is
  `--no-libraries`, which `ag2o lsp` now accepts.
- The server also registers a `**/*.agda-lib` watcher. A created, changed or
  deleted library file re-checks every open local document. Each check
  resolves libraries afresh, so nothing stale is retained.

## Rationale

Re-checking every open document on a library file event is simpler and
more robust than recording the listed directories as dependencies: the
directories are canonical paths while editor URIs need not be (for example
a workspace under a symbolic link such as macOS `/tmp`), and a new library
file can change the owner of a module in any directory below it. Library
file edits are rare and the open documents are bounded (128), so the cost
is a bounded burst of checks that reuse the checked imports.

Resolving libraries per check costs a few directory listings per distinct
module directory, memoized within the check, the same as `ag2o check`.

## Evidence

- `agda-oxide/semantics/check/owning_library_test.ml`: flags and includes,
  memoized walks, dependencies, and Agda's library errors.
- `agda-oxide/bin/cli_check_test.ml`: the existing command-line library
  cases still pass through the shared module.
- `agda-oxide/lsp/lsp_library_test.ml`: in-process session with a library
  `--safe` flag and include directory, and re-checks on library file events.
- `agda-oxide/bin/agx_library_test.ml`: a stdio `ag2o lsp` replay where a
  module under `flags: --cubical` publishes no diagnostics and its goal shows
  the path and interval context, while the same module without a library and
  with `--no-libraries` is rejected.
- Manual stdio replay on Cubical f92da774 (`cubical.agda-lib`:
  `--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch
  --guardedness`), opening `Cubical/Foundations/Prelude.agda`,
  `Cubical/Algebra/Group/Base.agda` and a probe module with
  `sym' p i = {! !}` under `Cubical/Foundations/`, on a 32-vCPU Linux
  testbox:

  | Server | Prelude | Group/Base | Probe goal |
  | --- | --- | --- | --- |
  | `ag2o lsp` | 0 diagnostics | 0 diagnostics | `p : PathP …`, `i : I` in goals and infoview |
  | `ag2o lsp --no-libraries` (the old behavior) | `[InfectiveImport]` at `Cubical/Core/Primitives.agda:8:1` | same | check stopped before the goal |

  The whole session took 1.4 s; `ag2o check` of the two modules 0.64 s.

`owning_library.agda` models the search order (library include directories
before explicit ones). It is a model, not a refinement proof of the
implementation.

## Open questions

- Agda also reads libraries named in `~/.agda/libraries` for `depend:`.
  Both commands still leave those to `--include`.
