# Apply the library file that owns each module

agx ignored `.agda-lib` files. Pinned Agda 2.8.0 applies the `flags:` field
of the library file that owns a module before that module's own `OPTIONS`
pragmas, and adds the `include:` directories of the checked file's library to
its search path. The pinned corpus depends on this: the Cubical library sets
`--safe --cubical --no-import-sorts --guardedness` in `cubical.agda-lib`, the
agda2hs libraries set `--erasure --no-projection-like`, and the standard
library sets `--warning=noUnsupportedIndexedMatch`. agx checked those modules
without these options, so a measurement could count a module as accepted
under weaker options than its library declares.

## Rule

[`Agda_lib`](../../agda-oxide/syntax/agda_lib/agda_lib.mli) follows
`Agda/Interaction/Library.hs` and `Agda/Interaction/Library/Parse.hs`:

- A library file parses into a typed value: `name`, `include` paths (spaces
  separate them, a backslash escapes a space or a backslash), `depend` names
  (commas or white space separate them), and the words of `flags`. Line
  comments start at `--` followed by white space, so `--warning=…` stays an
  option. Indented lines continue the previous field. A field without a
  colon, a field name with spaces, content before any field, a duplicate
  field, and a `name` that is not one word are errors with Agda's messages.
  Unknown fields are kept for warnings.
- The library file that owns a module is the only `.agda-lib` file in the
  module's directory or in the nearest ancestor that has one. Two such files
  in one directory are an error. A directory that cannot be listed for lack
  of permission ends the search without a library, as in Agda (issue #7331).
- `LibTooFarDown`: the library file of module `A.B.C` in `dir/A/B` must be at
  least two directories above that directory.

The parser and the search take file contents and directory listings as
values. The executable root owns the file system: `Cli_io.Directory` returns
a directory's canonical path, parent, and library files, and library files
are read through `Cli_io.File` with a 1 MiB bound. The CLI resolves the
library of the checked file and of every imported module and passes it to the
checker with the module's source (`Check.Loaded (path, source, library)`).
[`Pragmas.file_options`](../../agda-oxide/semantics/elab/declarations/pragmas.ml) applies
the flags before the module's pragmas with the same option semantics,
`--safe` check, and refusal of unimplemented settings that pragmas get. A
library file that cannot be read or parsed, an ambiguous directory, and a
library file too far down are reported at the start of the module.

The import cache compares a cached import's library along with its path and
bytes, so a restored import was checked with the same options.

`agx check`, `prove`, `run`, `build`, and `dump` apply libraries by default,
as Agda does. `--no-libraries` turns them off, as in Agda. The language server
does not yet look up libraries. The corpus harness runs `agx check` on each
fixture file, so its measurements now use each library's options.

`depend:` is parsed but not resolved: agx has no registry of installed
libraries (`~/.agda/libraries`). A dependency's modules must be reachable
through `--include`, which is how the corpus manifest already lists them.
A dependency's flags still apply to its own modules, because each module gets
the flags of the library file that owns it.

## Evidence

- [`agda_lib_test.ml`](../../agda-oxide/syntax/agda_lib/agda_lib_test.ml)
  covers every field, comments, escapes, each parse error, the search, the
  ambiguous directory, and `LibTooFarDown`.
- [`cli_test.ml`](../../agda-oxide/bin/cli_test.ml) checks in-memory
  projects: an import found through a library's `include:` is checked under
  the library's `--safe` and rejected for its postulate, while
  `--no-libraries` accepts it; the library errors and an unimplemented
  library option are reported at the module.
- [`agda_lib.agda`](../../agda-oxide/syntax/agda_lib/agda_lib.agda) proves,
  for a model of the search, that directories without library files are
  skipped and that the nearest library file wins. This is a specification
  proof about the model, not about the OCaml code.
- Real checks: `Haskell/Prim.agda` in agda2hs is still refused (it needs
  `--erasure`), `Cubical/Foundations/Prelude.agda` is now refused as
  `unsupported: option --cubical` at its first line instead of being checked
  without `--cubical`, and the standard library and agda-categories modules
  tried are accepted as before.

- Corpus, all five fixtures on one testbox, the same binary with and
  without `--no-libraries` (`x corpus --no-libraries`): 1,152 of 2,919
  accepted with libraries against 1,153 without. Per fixture: standard
  library 850/1,187 both, agda-categories 302/502 both, agda2hs 0/103 both,
  agda 0/36 both, cubical 1/1,091 → 0/1,091. Two modules changed:
  - `Cubical/Experiments/CohomologyGroups.agda`, accepted → refused as
    `unsupported: option --cubical`. Its library sets `--cubical`, which
    agx does not implement, so the earlier acceptance was a check under
    weaker options than Agda's. This is the only accept→reject change.
  - `Categories/Category/Instance/Properties/Setoids/CCC.agda`, timeout →
    rejected at its import `Categories/Category/Instance/EmptySet.agda:21:14`,
    which both runs reject. Whether the importer times out first depends on
    the box's load, not on the library.
- The conformance test declares the fixtures' `.agda-lib` files as inputs, so
  its sandbox sees the same libraries as a direct check.

## Open questions

- Resolve `depend:` against a libraries file when agx gains one, and report
  Agda's `LibNotFound`.
- Report `LibUnknownField` warnings.
- The oracle runs Agda with `--no-libraries` and the manifest's `flags`, which
  merge the flags of several library files of one fixture. Running the
  oracle with libraries would match agx exactly.
