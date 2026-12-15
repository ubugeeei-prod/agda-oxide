# Library files: one owner, flags first, imports checked per module

[Decision 0526](0526_library_files.md) applies the `flags:` of the library
file that owns a module before the module's `OPTIONS` pragmas. Its proof
covered only that the search skips empty directories and stops at the nearest
library file. This record states the three properties a caller relies on and
proves them for models: a module has at most one owning library file, the
module's pragmas take precedence over its library's flags, and the import rules
for infective and coinfective options hold across library boundaries.

## Rule

- The owner of a module is the single `.agda-lib` file in the nearest
  directory, starting from the module's directory, that has any. A directory
  with two or more such files is an error, not a choice. No library file means
  no library.
- The library's flags act as one pragma placed before the module's `OPTIONS`
  pragmas. A later write to an option wins. The `--safe` refusal runs after
  the flags and after each pragma, so a pragma cannot take back a refusal.
- An import compares the importer's options with the imported module's, each
  computed from its own library's flags and its own pragmas
  ([`elab.ml`](../../agda-oxide/semantics/elab/driver/elab.ml) passes
  `e.options` and `interface.options` to `Options.incompatible_import`).
  The libraries do not otherwise take part.

## Specification

[`agda_lib.agda`](../../agda-oxide/syntax/agda_lib/agda_lib.agda):

- `Owns ds n` states ownership without the walk: every directory below `n`
  holds no library file and directory `n` holds exactly one.
- `locate-sound` and `locate-complete`: `locate ds ≡ owner n` exactly when
  `Owns ds n`.
- `owner-unique`: two owners are the same directory.
- `ambiguous-has-no-owner` and `none-has-no-owner`: when the walk reports
  an ambiguous directory or nothing, no library file owns the module.

[`options.agda`](../../agda-oxide/semantics/elab/options/options.agda):

- Options are numbered booleans and a pragma is the list of values it
  writes. `module-options` applies the flags, then the pragmas.
- `apply-last`: an option holds the last value written to it.
  `pragma-wins`: an option that a pragma writes ignores the flags.
  `flag-stands`: an option that no pragma writes keeps the flags' value.
- `flags-refusal-final`: a refusal after the flags stands whatever the pragmas
  say.
- `library-sets`: an option that no pragma can switch off, like `--safe`,
  stays on in every module of a library whose flags set it.
- `Imports k j` is a chain of accepted imports for option `j` between modules
  of any libraries. `across`: the compatibility of the ends follows.
  `safe-library-reaches-safe`: a module that uses `--safe` reaches only
  modules that use it, set by their library or by their own pragma.
  `infective-library-reaches-importers`: an infective option that a library
  sets for its modules is used by every module that imports them, directly or
  indirectly.

These are specification proofs about models, not refinement proofs of
`agda_lib.ml`, `pragmas.ml`, or `elab.ml`. The models omit the following:

- Implied defaults: `--safe` also changes the default of `--sized-types`,
  and `--with-K` and `--without-K` change that of `--erased-matches`. Only
  plain writes are modelled.
- The listing failure that ends the search (issue #7331), `LibTooFarDown`, and
  parse errors.
- `depend:` resolution, which agx does not implement. A dependency's modules
  are found through `include:` or `--include`.

The model assumes that agx applies the flags of the library of each module,
the imported modules included (`Cli.loader` resolves a library per imported
path), and that `Pragmas.file_options` checks `--safe` once after the flags,
as Agda does for a library's single options pragma.

## Conformance

[`cli_test.ml`](../../agda-oxide/bin/cli_test.ml), case "should check an
import from another library by each module's own options", runs agx on an
in-memory project. `/c/c.agda-lib` owns `Root.agda` and includes the
directory of `/c/b/b.agda-lib`, which owns `Dep.agda`. Pinned Agda 2.8.0
gave the same verdict on the same files on disk for every case:

| `c` flags | `b` flags | `Dep` pragma | verdict |
| --- | --- | --- | --- |
| `--safe` | none | none | `CoInfectiveImport` |
| `--safe` | `--safe` | none | accepted |
| none | `--safe` | none | accepted |
| `--safe` | none | `--safe` | accepted |
| none | `--prop` | none | `InfectiveImport` |
| `--prop` | none | none | accepted |
| none | `--prop` | `--no-prop` | accepted |
| `--without-K` | `--without-K` | `--with-K` | `CoInfectiveImport` |
| none | `--safe` | `--allow-unsolved-metas` | `SafeFlagPragma` |
| none | `--allow-unsolved-metas` | `--safe` | `SafeFlagPragma` |

## Divergence

With `flags: --without-K` in `b` and `--with-K` in `Dep`, and no flags in an
importer that is not `--without-K`, both reject the import as
`InfectiveImport`. Agda reports two errors, naming `--erased-matches` and
then `--erasure`. agx reports one error and names `--erasure`, the first
incompatible option in its own order. The verdict agrees and the message
differs, so the conformance table does not include this case.

## Open questions

- Model the implied defaults of `--safe`, `--with-K`, and `--without-K` if a
  library case depends on them.
- Report every incompatible option of an import in Agda's order.
