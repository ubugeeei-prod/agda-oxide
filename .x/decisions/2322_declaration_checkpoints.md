# 2322. Resume editor checks from checkpoints between declarations

Owner goal, 2026-12-16: an editor loop far lighter than existing tools.
[Decision 2306](2306_lsp_read_ahead.md) measured that a keystroke rechecks
every declaration of the root, and that error recovery checks the whole
file again after blanking the declaration that failed.

## Decision

- **Checkpoints.** A boundary handler (`Elab.boundary`) sees the root
  module's check between any two of its top-level declarations
  (`Declaration_order.check ?boundary ?resume`). At a quiet boundary it can
  take a checkpoint (`agda-oxide/semantics/elab/driver/elab_checkpoints.ml`):
  a private copy of the session and the kernel's entries
  (`Elab_session.fork_session`, `Term.fork`), the module's elaboration
  state, the top-level loop's frame, navigation (`Resolutions.fork`), and
  what entering the module saved. A boundary is quiet when no declaration
  is under way: no open generalization, postponed definition, obligation,
  clause compilation, solution trail or operand capture, and every
  suspended computation the copy holds is forced. A copy keeps no
  callable of the check it came from.
- **Admission.** A check of a new text may continue from a checkpoint when
  the text agrees with the checkpoint's text byte for byte, token for token
  and declaration for declaration before the boundary, and in everything the
  root computes from its whole file before its first declaration: the top
  level's fixities, POLARITY pragmas and queued `syntax` declarations, the
  leading OPTIONS pragmas, the erasure and `--warning=error` checks, the
  library flags, and navigation. The whole file's syntactic warnings are
  recomputed and replace the old file's. An embedded builtin module is
  never resumed, since its declarations depend on its exact text.
- **Searches of the whole text.** An import searches the root's whole text
  for names that warn on use and charges for its length. The root records
  each search; a resumed check repeats them on its own text, requires the
  same answers, and moves the steps before the boundary by the difference.
  A checkpoint taken by a resumed check records its own text's charges.
- **Store.** `Check.from_syntax_editor` keeps checkpoints per file
  (`agda-oxide/semantics/check/check_checkpoints.ml`). A check resumes from
  the deepest admitted checkpoint once every module the checkpoint's check
  loaded resolves to the same path, library and bytes, as for import
  prefixes ([1361](1361_editor_import_reuse.md)), and the budget covers the
  steps before it. A first check takes a checkpoint before the first
  declaration that changed since the file's last check, and checkpoints
  spaced by root steps before that byte, or over the whole file when
  nothing changed. Error recovery's further checks (`~further:true`) resume
  but take none, so recovery after an edit starts at the edited
  declaration. At most eight checkpoints and 1M kernel entries in all, two
  at edited declarations and four spaced ones per file, least recently
  used evicted first. Checkpoints need the reference evaluator.
- **Interruption.** Each check tests an optional `interrupt` at every
  boundary and raises `Check.Cancelled`. A stopped check leaves only
  checkpoints of declarations it checked completely, and `Sync` keeps no
  result for it. The language server does not pass an interrupt yet.

## Two step-count fixes found on the way

- `Interface.imported_globals` extends the newest range when the next
  import continues it. A check that restored an import prefix saw one
  range where a check of every import saw one per import, and marking a
  definition for inlining charges a step per range, so restored checks
  finished with up to one step per import more left than a check from the
  start. This predates checkpoints; a `check_editor_test` case shows it.
- `Term.fork` keeps the evaluation scope's `depth_bound`, the deepest
  stack a cached read has needed, which decides which cached reads later
  conversions may reuse.

## Evidence

- `check_checkpoints_test.ml` applies seeded random edit sequences (blank
  lines, comments, stray and deleted characters, appended declarations,
  reverts) to every owned feature file and to a project with imports and a
  warned name, and compares after every edit the result, remaining steps,
  recovered errors, navigation occurrences and highlights with a check from
  the start. It also covers changed imports, interruption and the bounds.
- `elab_checkpoints_test.ml` resumes from every boundary of a small module,
  refuses edits before a checkpoint and new fixities or POLARITY pragmas
  after it, and resumes across three texts of different lengths.
- Out of tree, the same comparison ran on standard library and Cubical
  modules with their library flags (seeded 14 to 24 edits each, about
  600 checks: `Data.Nat.Properties`, `Data.List.Properties`,
  `Data.Vec.Properties`, `Data.Integer.Properties`, `Data.Fin.Properties`,
  `Cubical.Foundations.HLevels`, `Cubical.Foundations.Path`,
  `Cubical.Data.Nat.Properties`, and others). After the fixes above every
  check agreed; before them, Cubical `Path` and `HLevels` differed in
  remaining steps only.
- `elab_checkpoints.agda` proves in a model that resuming equals checking
  from the start under the two hypotheses, that repeated searches keep the
  steps of every generation consistent, and the budget arithmetic.
  `check_checkpoints.agda` proves that the result is independent of which
  admitted checkpoint the store chooses, that eviction keeps the bound, and
  that only completed interruptible checks are reported. These are
  specification proofs about models, not refinement proofs of the OCaml
  code.
- On a loaded laptop (not a benchmark), the rechecks of
  `Data.Nat.Properties` in that run, error recovery included, took 14 to
  160 ms with checkpoints and 0.5 to 3 s from the start without any cache. Language-server latency has not
  been measured with `./x bench-lsp-session` yet.

## Open questions

- Measure keystroke and typing latency with `./x bench-lsp-session` on a
  Testbox and record it.
- Pass the editor reader's "a change is waiting" test as `interrupt` from
  `ag2o lsp` and `Lsp.run ?ready`, and treat a cancelled change as
  deferred.
- Checkpoints copy every kernel entry, imports included. Sharing entries
  that no root check writes would make a checkpoint cheaper.
- A navigation-only lookahead (`Resolutions.operator_parts`) can scan past
  the boundary; it never affected the differential runs.
