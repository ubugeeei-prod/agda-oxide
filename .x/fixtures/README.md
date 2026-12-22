# Compatibility corpus

`git/` contains pinned, locally editable upstream repositories. Gitlinks preserve
the exact revisions; their licenses and per-file notices remain in those
repositories. They are test inputs, not production dependencies. Initialize with
`git submodule update --init`. The top-level fixtures supply the corpus and
its include roots. Agda's nested submodules are outside that scope.

`owned/` contains original agx test cases. A valid case and an invalid case are
different outcomes: a negative test passes only if its expected diagnostic is
produced. An infrastructure error is never an expected rejection.

`javascript/` runs the JavaScript backend's conformance check once per
playground example and top-level owned fixture: `verify javascript-rules`
generates the rules from the inventory, and each module's agreeing values and
refused definitions are in `.snap/javascript/<group>/<name>.snap`. A run is
bounded by a 60-second Node limit and the evaluator's step budget.

`commonmark/` holds the CommonMark specification `spec.txt` version 0.31.2
by John MacFarlane, unmodified from
<https://github.com/commonmark/commonmark-spec/blob/0.31.2/spec.txt>, and
`gfm-extensions-spec.txt`, the `(extension)` sections of the GitHub
Flavored Markdown specification 0.29-gfm
(<https://github.com/github/cmark-gfm/blob/master/test/spec.txt>), both
under [CC-BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Both
files were copied from ox-content's vendored test fixtures
(`crates/ox_content_renderer/tests/spec_fixtures/`), which keep the same
bytes and provenance; their SHA-256 digests begin `257c41ad` and `dbf7266c`.
They are test data only. `commonmark_test.ml` compiles ag2o-markdown to
JavaScript with `ag2o build --target js`, renders every example with Node
and compares the HTML byte for byte, without normalization. The pass counts
per suite and section and the failing examples are the snapshot
`.snap/conformance.snap`.

`owned/rejected/` groups modules that pinned Agda rejects by category, such as
`positivity`, `termination`, and `unification`. The first line of each module
names the upstream error, as in
`-- Pinned Agda 2.8.0 rejects this module with [UnequalTerms].`, and
`./x oracle` confirms that Agda reports it. `check_outcome_test.ml` requires agx to
exit with status 1 on every module and compares its compact diagnostics with
the category's snapshot in `.snap/rejected_<category>.snap`. Agreement on
rejection is checked; agreement on the reason is reviewed in the snapshot.

[`upstream_rejected.tsv`](upstream_rejected.tsv) selects cases from the pinned
Agda checkout's `test/Fail` directory. Every tab-separated row gives an
unchanged upstream filename, its Agda error code without brackets, and an
agx compact diagnostic fragment including the diagnostic stage. Separate
multiple Agda codes with commas when unlocated diagnostics come first and
the last code is reported in the selected source. For example,
`UnsolvedConstraints,UnsolvedMetaVariables` requires the constraint summary
followed immediately by the located error. Prefix the agx fragment with
`@line:column: ` to check a particular source position. An optional
fourth column lists supporting source paths relative to Agda's `test/`
directory, separated by commas. Include direct and transitive imports that
are outside the builtin library, for example
`Common/Equality.agda,Common/Level.agda`. Check that both diagnostics report
the same rule before adding a row.

`./x check` runs one sandboxed agx test per row. The test requires exit 1 and
the expected first diagnostic in that file. Dune tracks each case and its
declared supporting files. The include roots are Agda's `test/Fail` and
`test/` directories. Run just this suite with
`dune build @.x/fixtures/upstream_rejected/runtest`. `./x oracle` also checks
each selected case with pinned Agda, in a private copy of its declared files,
requiring exit 42 and the recorded initial sequence of errors. Append
`@unlocated` to the last code when the listed errors have no source
position and make up the entire diagnostic sequence. Run
only this part of the oracle with
`./x oracle --upstream-rejected`.

[`upstream_accepted.tsv`](upstream_accepted.tsv) selects unchanged modules
from Agda's `test/Succeed` directory. Each row gives a filename and an optional
second column for supporting files in the same format as the rejection
inventory. The include roots are `test/Succeed` and `test/`. Each Dune test
requires agx to exit 0 and report that it checked the selected source.
An optional third column lists the warning codes that both checkers must
report in the selected source, separated by commas. Leave the second column
empty for a warning case without supporting files. Warning checks use the
categories recorded in the upstream `.warn` files and allow additional
diagnostics. Use `Code@line:column` to also require the start of the warning
at the given one-based position. List each position when the same warning
should appear at several places in the source. Run the suite with
`dune build @.x/fixtures/upstream_accepted/runtest`. `./x oracle` also checks
the selected modules with pinned Agda using private copies of the declared
inputs. Select only that suite with `./x oracle --upstream-accepted`.

Both suites read an adjacent upstream `.flags` file when it exists. The
supported options are `--safe`, `--double-check`, and `--no-double-check`.
`--safe` is passed to both checkers, including when they check imports. Agda
runs with `--double-check` by default, as in its upstream test driver. The
`--no-double-check` override disables that extra Agda pass. agx uses its
single normal type-checking pass. Dune tracks each case's flag file as an
input, and an unsupported flag fails the selected case.

`owned/features/` transcribes every feature of the Agda user manual's
language reference as owned cases, one directory per manual page in reading
order: `ch01_lexical_structure` to `ch50_foreign_function_interface`. Agda
rejects a module name part that is a keyword, so eleven directories fuse it
with the next word, as in `ch08_datatypes` and `ch23_withabstraction`. A case
is `chNN_<chapter>/exNN_<case>.agda` with module `chNN_<chapter>.exNN_<case>`,
and the include root is `owned/features`. After any `{-# OPTIONS … #-}`
pragma, each case begins with a header of `-- key: value` lines:

```agda
-- feature: data_types/indexed datatypes
-- expect: reject
-- agda-error: not strictly positive
-- note: optional, repeatable
module ch08_datatypes.ex03_indexed_vector where
```

`feature` starts with the manual page name (`data_types` or `data-types`) or
the directory's spelling of it (`datatypes`). `expect` is `accept` or
`reject`, and a rejected case names one line of pinned Agda's output in
`agda-error`; Agda wraps long lines at about 80 columns. A `-- key: value`
line is a field when its key is one of these four or a lowercase compound
such as the misspelled `agda_error:`, which is an error. Every other comment
in the block, including wrapped prose that starts with `word:`, is free text.
The free comments, or else the first comment paragraph after the `module`
line, explain the case. Cases use only `Agda.Builtin.*` and `Agda.Primitive`,
and may import cases of their own chapter. The
[typed parser](../verify/feature_case.mli) rejects any other header, path,
module name, or import, and that fails every command below.

`./x oracle` checks each case with pinned Agda 2.8.0 as
`agda --no-libraries -i owned/features <case>`, in a private copy of the case
and the siblings it imports, so interface files never enter the tree. An
accepted case must exit 0. A rejected case must exit 42 with its
`agda-error` text in the output. Any other status, a timeout after 300 s, or
another Agda version fails as an infrastructure error. `./x oracle --features`
checks only the feature cases, and `./x oracle --features ch08` (or
`ch08_datatypes`, `datatypes`, `data_types`) checks one chapter; `--jobs N`
bounds the concurrent Agda processes (default 4).

`feature_test.ml` runs `agx check` on every case through Dune rules that
`verify feature-rules` generates from the inventory into `features/`. Each
case is one rule whose inputs are the case and the siblings it imports, so a
change reruns only the affected cases. A run is bounded to 60 s; a timeout,
signal, usage error, or I/O failure fails the rule and is never recorded. Per
chapter, the outcomes (accepted, rejected, unsupported, or exhausted, with
the first diagnostic line, normalized) are compared with
`.snap/feature_<chapter>.snap`. agx accepting a case that Agda rejects fails
the gate unless `feature_known_wrong_acceptances.txt` lists it as
`<path>: <owner>: <rule>`; a listed case that agx stops accepting fails too,
until the fixing commit removes its entry. Check one chapter with
`dune build @.x/fixtures/features/ch08_datatypes`, and stage and review its
snapshot with `./x snap test @.x/fixtures/features/ch08_datatypes`,
`./x snap review`, and `./x snap accept PATH`.

`./x feature-matrix` regenerates the [feature matrix](owned/features/README.md)
and each chapter's README from the case headers and explanation comments,
the snapshots, and the known list. A chapter README lists every case on one
line with its topic, explanation, pinned Agda's expectation, and agx's
recorded outcome. The matrix is not a test: regenerate it after accepting
snapshots. See [the decision record](../decisions/0474_feature_cases.md).

## Project coverage

The [52 pinned repositories](manifest.json) include the standard library,
Cubical, agda-categories, agda2hs, Agda itself and
[47 additional projects](../bench/history/2026_12_13_library_inputs/README.md).
See the [selection criteria](../decisions/1060_project_fixtures.md) and the
[three type theory projects](../decisions/1080_type_theory_projects.md).
The manifest records
the exact revisions, upstream Agda 2.8.0 smoke entrypoints, and native
coverage roots. Agda's smoke cases use its positive regression tests and
the oracle's installed primitives. The native snapshot checks the pinned
primitive source files directly. The corpus collector and the verification
driver read `manifest.json` through one [typed parser](../verify/manifest.mli).

The agda2hs v1.4 checkout retains its MIT license file and its Cabal
metadata, which declares BSD-3-Clause. The corpus uses its Agda source as
test input. The versioned results report the Agda source checks, without
exercising Haskell generation or upstream's full regression suites.

Run `./x corpus --fixture agda_unimath --jobs 4` for one library, or
`./x corpus` for all inventories. Each inventory covers regular tracked files
under `coverage_roots` with the selected `coverage_extensions` (default
`.agda`). The [goal](#coverage-goal) covers the files Agda accepts. The `entrypoints` are smoke tests
accepted by Agda 2.8.0. An `oracle_probe` is a candidate outside the smoke
suite. Neither affects the denominator. Recorded runs
live in the [benchmark history](../bench/README.md#compatibility-collection), and
the [root README](../../README.md#package-coverage) cites the most recent one.
The oracle smoke command is `./x oracle`.

### Coverage goal

The goal is to accept every pinned file that Agda 2.8.0 accepts. Some
projects need another Agda version, a fork or a missing dependency.
Accepting a file that Agda rejects is not progress towards the goal.

Report two rates. The first divides by every inventoried file and keeps the
totals comparable with earlier runs. The second leaves out the files that
Agda rejects. State their number and reasons next to it.

A file is left out only if Agda rejects it, or a file it imports, under
each of these configurations:

- the project's own library file
- the include paths and flags in the manifest
- the same include paths without flags

A timeout, exhausted memory or a failure of the test setup leaves the file
in the goal. So does a file that Agda accepts only without `--double-check`,
which needs its own decision. See the
[rationale](../decisions/3579_agda_accepted_coverage.md).
