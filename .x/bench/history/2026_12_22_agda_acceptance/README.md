# Which unchecked files does Agda 2.8.0 accept?

The [ledger](../2026_12_22_cast_deterministic/current.txt) records 6,516 of
9,424 files in the 47 additional projects. We ran Agda 2.8.0 on the other
2,908 to apply the [coverage goal](../../../fixtures/README.md#coverage-goal).

| Result | Files |
| --- | ---: |
| Accepted | 179 |
| Undetermined | 65 |
| Rejected | 2,664 |

Leaving out the rejected files, Ag2O has recorded **6,516 of 6,760**
(96.39%). Over every file the rate remains 69.14%.

## Correction of 2026-12-25

Agda rejects 21 of the 65 undetermined files under every setup. They have moved
to the rejected files in [the ledger](files.tsv), which now has 179 accepted, 44
undetermined and 2,685 rejected files. The goal is **6,739** files instead of
6,760. No recorded file is among them. The tables on this page show the original
run.

| Files | Agda error |
| --- | --- |
| 8 in `abstract_binding_trees/src/experimental` | UnequalTerms in `AbstractBindingTree.agda` at 71:31 |
| 8 in `abstract_binding_trees/src/sub-normal-form` | UnequalTerms in `AbstractBindingTree.agda` at 66:31 |
| `OldMap`, `junk/CastLogRel` and `junk/StepIndexedLogic` in `abstract_binding_trees`, `misc/scraps/UABetaOnly…` in `licata_hott` | ModuleDefinedInOtherFile |
| `ial/cruft/int.agda` | AmbiguousTopLevelModuleName |

The two directories are second copies of the library, so each was checked as its
own source root next to the standard library. Agda reported the error for
`AbstractBindingTree`, `ABTPredicate`, `MapPreserve` and `GenericSubstitution`
(with `--without-K`) in the first, and for `AbstractBindingTree`,
`GenericSubstitution` and `Syntax` in the second. The other nine import the
rejected `AbstractBindingTree`.

The name in the header of the next four files belongs to a different path, which no
source root can change. `ial/cruft/int.agda` imports `bool` from a root that has
another `int.agda`; without that root, `bool` is missing.

## Method

Each project was copied with its dependencies. A file ran with the project's
library file, then with the manifest's paths and flags, then without flags.
Files rejected by all three ran again with the library files present, and
once with a source root taken from the module name. Each run had 200 seconds
and a 9 GB heap. A file importing a rejected one was not run again.

[Every file](files.tsv) lists its result, Agda's error and the import that
caused it. A file is undetermined if its own library configuration timed out,
or if only the setup explains the failure: two files defining one module,
several library files in a project, or missing flags. Undetermined files stay
in the goal.

`one_lab/src/Prim/Type.lagda.md` alone stops 763 files:

| File | Files it stops | Agda error |
| --- | ---: | --- |
| `one_lab/src/Prim/Type.lagda.md` | 763 | OptionError |
| `hott_agda/core/lib/Funext.agda` | 320 | InstanceNoCandidate |
| `kitcat/src/Core/HLevel/Base.lagda.md` | 268 | TerminationIssue |
| `cubical_categorical_logic/Cubical/Categories/Instances/Fiber.agda` | 261 | FileNotFound |
| `licata_hott/lib/First.agda` | 228 | ParseError |
| `categories/Categories/Support/Equivalence.agda` | 134 | FileNotFound |
| `hott_intro_agda/book/W-types.agda` | 67 | TerminationIssue |
| `equality/src/Equality/Path.agda` | 62 | OptionError |

## By project

Projects that are complete are omitted.

| Fixture | Recorded | Left to check | Undetermined | Rejected by Agda | Recorded / goal |
| --- | ---: | ---: | ---: | ---: | ---: |
| `abstract_binding_trees` | 36 | 1 | 24 | 40 | 36 / 61 |
| `agda_calf` | 50 | 3 | 0 | 20 | 50 / 53 |
| `agda_frp_js` | 0 | 0 | 0 | 33 | - |
| `agda_unimath` | 3,025 | 44 | 2 | 0 | 3,025 / 3,071 |
| `aopa` | 10 | 0 | 2 | 52 | 10 / 12 |
| `cart_cube` | 4 | 0 | 0 | 59 | 4 / 4 |
| `categories` | 19 | 0 | 0 | 138 | 19 / 19 |
| `cedille` | 24 | 0 | 0 | 26 | 24 / 24 |
| `club` | 52 | 2 | 0 | 21 | 52 / 54 |
| `cs410_14` | 16 | 3 | 0 | 29 | 16 / 19 |
| `cs410_17` | 8 | 5 | 0 | 11 | 8 / 13 |
| `cubical_categorical_logic` | 93 | 1 | 0 | 310 | 93 / 94 |
| `equality` | 107 | 34 | 0 | 62 | 107 / 141 |
| `from_nothing` | 6 | 0 | 0 | 1 | 6 / 6 |
| `generic_syntax` | 1 | 0 | 0 | 59 | 1 / 1 |
| `gentle_reflection` | 0 | 0 | 0 | 2 | - |
| `graded_type_theory` | 438 | 0 | 34 | 0 | 438 / 472 |
| `hott_agda` | 21 | 0 | 0 | 320 | 21 / 21 |
| `hott_game` | 11 | 21 | 0 | 0 | 11 / 32 |
| `hott_intro` | 13 | 4 | 0 | 33 | 13 / 17 |
| `hott_intro_agda` | 33 | 0 | 1 | 67 | 33 / 34 |
| `hott_uf` | 6 | 0 | 0 | 3 | 6 / 6 |
| `ial` | 79 | 0 | 1 | 11 | 79 / 80 |
| `kitcat` | 91 | 0 | 0 | 269 | 91 / 91 |
| `licata_hott` | 10 | 0 | 1 | 295 | 10 / 11 |
| `one_lab` | 0 | 0 | 0 | 763 | - |
| `schmitty` | 20 | 2 | 0 | 26 | 20 / 22 |
| `standard_library_meta` | 58 | 17 | 0 | 0 | 58 / 75 |
| `system_f` | 0 | 0 | 0 | 9 | - |
| `type_topology` | 993 | 42 | 0 | 0 | 993 / 1,035 |
| `x86_agda` | 5 | 0 | 0 | 5 | 5 / 5 |

## Direct checks of FRP.JS

The transitive audit stops 31 files at `FRP/JS/Level.agda`. In a direct
[per-file replay](frp_js.tsv), all 33 checks fail to parse a
`COMPILED_JS` pragma, 26 in the input and seven in an import. This
leaves the count unchanged. Use a fresh export of `c7ccaca62` with
standard-library at `2a5a0dec0` and run
`agda --no-libraries -i src/agda -i ../standard_library/src "$file"`
once per file. The project has no descriptor or manifest flags.

Release `41c311222` rejected all 33 files with manifest roots and
default limits. Reference, cached, native and projection modes
agreed on exit status, stdout and stderr in 132 one-job checks with
compact diagnostics. The first error was an unsupported pragma in
32 checks per mode, sometimes in an import. The remaining file,
`Size.agda`, required `--sized-types` at 8:1.

## Limits

The recorded files were checked at many revisions, and this run did not
repeat them. Checks at `c62e723c9` found recorded modules that no longer
pass, so the current build may accept fewer. Acceptance here does not use
`--double-check`. Agda's own primitive sources are outside the 47 projects.
