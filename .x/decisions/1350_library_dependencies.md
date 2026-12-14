# Resolve `depend:` among the libraries beside a library

Ag2O applied the `include:` and `flags:` fields of the library file that
owns a module and ignored `depend:`. Checking a module of `lib/agda/ui`
therefore needed an `--include` for `prelude` and `signals`. The generated
rules of the Markdown lane passed one for every transitive dependency
([benchmark record](../bench/history/2026_12_14_agda_markdown/README.md)).

Agda 2.8.0 resolves each dependency name against the libraries that its
`libraries` file installs. `Agda.Interaction.Library.findLib'` matches
`foo` against `foo` and every `foo-x.y`, and prefers the unversioned name,
then the highest version. A name with a version, such as `foo-1`, matches
only that version, ignoring leading zeros. Several equal best matches are
an `AmbiguousLib` error and none is `LibNotFound`. Dependencies are
resolved depth first in written order, each name once, and the include
directories of every resolved library are added.

## Decision

- [`Agda_lib.dependencies`](../../agda-oxide/syntax/agda_lib/agda_lib.mli)
  is a pure resolver with these rules. It takes the known library files
  and their contents as values and returns the resolved files in order and
  the names that matched none, or an ambiguity error.
- The known libraries are those in the directories beside the owning
  library's directory: each subdirectory of its parent that holds exactly
  one library file. Agda reads them from the `libraries` file instead,
  which stays out of scope. A workspace keeps its libraries side by side,
  as `lib/agda/*` does, so no file needs to be written. Library files that
  cannot be read or parsed are left out of that catalogue.
- The command line lists the subdirectories through a new
  `Cli_io.Subdirectories` input, which the executable root performs. It
  lists at most `Cli_io.subdirectory_limit` (256) subdirectories. The
  catalogue is computed once per directory and check.
- The checked file gets its own library's include directories followed by
  those of its dependencies. Each module keeps the flags of the library
  that owns it, so a dependency's modules use their own library's flags.
- A name that matches no library beside it is skipped, with its
  dependencies, and left to `--include`, as before. Agda may find it in
  its `libraries` file, which Ag2O does not read. For example,
  `agda-categories` in the owned fixtures depends on
  `standard-library-2.3` and its sibling is `standard-library-2.4`. Its
  conformance cases pass the include directories explicitly. An ambiguous
  name is the `[LibraryError] Ambiguous library` error.
- A library without `depend:` is resolved as before, without listing
  anything.

## Evidence

[`agda_lib_test`](../../agda-oxide/syntax/agda_lib/agda_lib_test.ml)
covers the version rules of the `findLib'` examples, a dependency cycle,
ambiguity and a missing library.
[`cli_test`](../../agda-oxide/bin/cli_test.ml) checks a module that
imports from a sibling library through `depend: base` (named `base-1.0`),
and accepts a module whose dependency is not beside it. The first run
of the owned fixtures reported a missing dependency as an error, which
broke the `agda-categories` cases above. Every module under `lib/agda`
now checks without `--include`, where the previous binary reported
`module not found: prelude.bool` for `lib/agda/ui/ui/html.agda`. The
owned fixtures and the command-line tests pass. Cubical's library file has
no `depend:` field, so the Cubical sample takes the unchanged path.

## Open questions

- Whether to read Agda's `libraries` and `defaults` files as well.
- The generated rules could stop passing `--include` for library
  dependencies.
