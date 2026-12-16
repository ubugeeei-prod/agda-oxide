# 2284. Give every module its own step budget

Owner decision, 2026-12-16. Until now `agx check --max-steps N` bounded
the kernel steps of a whole check: the steps of every imported module were
charged to the file that imported it, a reused import charged its recorded
cost, and with `--jobs 1` the files of one request shared a single
allowance. A Cubical module that imports `Cubical.Algebra.Group.GroupPath`,
which takes about 80 million steps by itself, exhausted the default
100 million before checking its own declarations. Coverage then measured
the cost of the import closure, not whether the module checks.

## Semantics

- Each module is checked with a budget of `--max-steps` kernel steps for
  its own check: the root file and every module it imports, directly or
  transitively, alike. The default stays 100,000,000.
- The steps spent checking an import are not charged to its importer.
  When the import finishes, the importer continues with what it had left.
- A reused import, restored from a snapshot of the parallel registry
  ([0216](0216_parallel_checked_imports.md)), the serial cache
  ([0333](0333_reuse_serial_imports.md)) or an editor prefix, charges
  nothing either. It is reused only if the recorded own cost of every
  saved module, and of the root's work before the checkpoint, fits in the
  current budget. Otherwise the root is checked from scratch, so a module
  that would exhaust its budget is never answered from a snapshot. A
  snapshot is only ever taken after all its modules checked successfully.
- Files named on the command line do not share steps, with or without
  `--jobs`. `agx prove` still shares its proof-search allowance and its
  solved-goal count across files, which are separate from checking steps.
- A module whose own check exhausts its budget fails with
  `resource: checking resource budget exhausted`, exit status 3. For an
  import the diagnostic names the import's path, at the last position its
  check recorded (`Term.origin`, or the start of the file), for example
  `Cubical/Algebra/Group/GroupPath.agda:…: resource: …`. The importer
  fails with it. Exhaustion stays a resource failure, never a typing
  verdict, and nothing caches the incomplete check.

The editor and language server, the playground and `agx prove` use the same
`check_module` path in `Elab_modules`, so a workspace's `max_steps`
(1,000,000 by default) is likewise a per-module budget.

## Bounds

The work of one check is at most the number of modules it checks times
`--max-steps`. Each module is checked at most once per root, and every
module's source is read through the byte allowance, so the number of
modules is bounded by the source bytes read (64 MiB per request in serial
checks, per file with several jobs). Recursion depth, the kernel arena's
global and metavariable limits, and the byte limits are unchanged. Depth is
per call chain, not cumulative. The arena limits bound memory that every
module of a session retains, so they stay session-wide. The byte allowance
bounds reading; the whole Cubical tree is 13 MiB, so no root's closure can
exhaust it.

`agda-oxide/bin/agx.agda` models the serial request: each file carries the
byte allowance forward, its verdict requires each module's cost to fit the
budget, replaying equal charges gives equal results, and a file whose
modules fit does at most `modules × budget` work.

## Implementation

`Term.t` gains a mutable `max_steps`. `Elab_modules.check_module` sets
`fuel` to it on entry to every module and, for an import, restores the
importer's remaining fuel on normal exit. An escaping
`Term.Resource_exhausted` from an import becomes
`Elab.Import_exhausted (resource, location)`, which `Check` reports as a
`Resource` diagnostic with `file` set. The CLI no longer threads remaining
steps between files. `Import_snapshot` records the total work and the
largest own cost of the saved modules; `fits` compares the largest one,
and restoration starts the root with the whole budget.
`Interface.cost` is now simply each module's own steps; `Interface.spend`
is no longer called.

## Consequences

Tests that measured a file's exact budget now measure the largest own cost
among the file and its imports (`Source_cases.least_steps`). The serial
CLI regression of 0333 now checks that every file and import has its own
budget. Later work may optimise back toward a cumulative bound; this record
is the reference point for that comparison.
