# Reuse checked imports across editor rechecks

## Decision

An editor recheck restores a private copy of the checker state after the
file's leading imports instead of elaborating them again. The language
server's file checks and the workspace's checks, which the playground
worker runs, share one cache per workspace through
`Check.from_syntax_editor`. It builds on the structural checkpoints of the
[serial batch cache](0337_share_serial_import_state.md) and the
[checked-import registry](0216_parallel_checked_imports.md).

- **Prefix.** The leading imports are every import without module
  arguments after the OPTIONS pragmas that begin the file, before any other
  declaration. As in [decision 0582](0582_leading_imports_after_options.md),
  the run starts in the preamble and continues into the body of a module
  without parameters. A file without a header begins with its body. The
  batch caches stop at the first import; an editor file usually starts with
  many.
- **Key.** A prefix is found by the root's library flags, the names it
  imports, and the spelling of its significant tokens up to its last
  leading import: the OPTIONS pragmas, the header, and each import with its
  directives, without comments and whitespace. These tokens decide the
  root's own work before the checkpoint, so a restored check can resync
  its budget there (below). Editing a module's leading documentation keeps
  the prefix; editing an import line selects another.
- **Validation.** The entry records every module that checking the prefix
  loaded, in order, with its path, library, and source. A restoration
  resolves each name again through the caller's loader and compares the
  path, the library, and the bytes exactly. This identifies each input by
  its content, and the exact comparison cannot be fooled by a hash
  collision. In the language server the loader prefers open buffers, so an
  edit to an open buffer that another open file imports fails the
  dependent's validation, as does a change on disk. A failed validation
  removes the entry and the same check records it again.
- **Capture.** The checkpoint is taken when the root has imported its last
  leading import, with the existing guards of `Import_snapshot.capture_with`:
  no root definition, no open evaluation, postponed conversion, solution
  trail, or operand capture. An import that fails, exhausts its budget, or
  is interrupted never reaches that point. A state whose generalizable
  telescopes are not yet forced is refused rather than encoded. The
  checkpoint keeps the declaration sites and builtin bindings that
  navigation recorded for the imports, so hover and definition locate
  imported names after a restoration.
- **Isolation.** The cache keeps a structural fork of the state. Every
  restoration forks it again, giving the recheck its own global and
  metavariable entries and elaboration tables while immutable terms stay
  shared ([decision 0337](0337_share_serial_import_state.md)).
- **Budget.** The recorded steps include the root's own work up to its last
  import, which a restored check does again. A restored check therefore
  starts with the whole budget, and when it imports its last leading import
  its fuel becomes the budget less the recorded steps, which is what a check
  of every import has left there. Both checks then spend the same steps;
  the tests compare the remaining steps. A budget below the recorded steps
  checks from scratch. Under an evaluation cache the restored state starts
  with an empty cache, so with an eval mode other than the reference one a
  restored check that exhausts its budget is checked again from scratch.
- **Bounds.** At most 8 prefixes, 16M recorded kernel steps, 1M kernel
  globals and metavariables, 32 MiB of recorded source, and 4096 recorded
  loads per prefix, all summed over the cache. Admission evicts the least
  recently used prefix until the new one fits, by a use counter rather than
  a clock, so eviction is deterministic. A prefix larger than the limits is
  not kept. `Workspace.create ~import_limits` sets them; a zero prefix
  limit disables reuse.

The loader of the language server's file checks
([decision 0356](0356_check_editor_imports.md)) gains a `speculate`
operation, as the CLI's has: it returns the same loader and a rewind that
restores the lookup count, the byte allowances, and the recorded paths, so
a check from scratch after a failed validation is charged as a cold check.

## Rationale

Elaborating imports dominated rechecks of import-heavy files. Restoring
them is cheap: the fork copies arrays of entries and tables, and
validation compares the bytes of each loaded module.

Keying by the root's tokens up to its last import, rather than by its
options and import names, is what makes the budget exact. With the names
alone, a restored check paid the root's own work before the checkpoint
twice, and finished a few steps short of a cold check. The cost is that an
edit to an import line misses the cache once. A first version keyed by the
raw bytes also missed on every edit to the comment that documents a module
above its header, which is common.

## Evidence

- `check_test.ml` ("check editor imports") compares every warm result with
  `Check.from_syntax`, including remaining steps: reuse while inputs match;
  invalidation by a transitive input's bytes and by its library flags; new
  prefixes for the root's options and library; comments and layout among
  the imports that keep the prefix; a budget below the recorded
  steps; a root that its imports reach; failing and exhausted imports that
  are not kept; a root failing after its imports that keeps the prefix;
  roots that each bind NATURAL, which a shared state would refuse; least
  recently used eviction and refusal of an oversized prefix.
- `lsp_test.ml` ("lsp editor imports") runs a warm and a cold language
  server side by side and compares every published diagnostic, hover,
  definition, and the semantic tokens after each step: edits in the root,
  an error, an edit to an open import, a disk change to a transitive
  import, an options change, an option that refuses an import, and closing
  the open import.
- The randomized re-check differential in `sync_test.ml` now uses a cold
  reference session.
- `workspace_test.ml` ("workspace imports") compares errors, results, and
  highlights of warm and cold workspaces over embedded imports.
- `check.agda` (`EditorImports`) proves that a validated prefix read only
  unchanged inputs and that admission keeps the most recent prefixes within
  the limit. `resolutions.agda` proves that the restored site table answers
  every lookup as a check of every import does. These are specification
  proofs about models, not refinement proofs of the OCaml code.
- [Measurements](../bench/history/2026_12_14_editor_imports/README.md).

## Open questions

- The playground worker reads no files: its documents import only the
  embedded library, so it gains little.
- Reuse stops at the leading imports. Checkpoints inside a file
  (prefix reuse) need quiet points between declarations.
- The bounds count steps, entries, and source bytes rather than bytes of
  heap, which Wasm cannot measure.
