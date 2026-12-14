# Coverage across pinned Cubical dependencies

[All checked paths](current.txt) · [Previous inventory](../2026_12_14_cart_cube/current.txt)

The 47 additional projects have **2,985 of 9,424** distinct checked
files (31.67%). This is a cumulative lower bound. A file contributes
once if it passes with any documented dependency revision. No single
dependency set is known to pass the entire union.

## Four other additions

The [four paths](other.txt) produced identical output and no diagnostics
in reference, cached, native and projection modes with the default
resource limits. They take the old inventory from 2,928 to 2,932.

| Project | File | Definitions | Project count |
| --- | --- | ---: | ---: |
| [agda-prelude](../2026_12_14_later_split/README.md) | Text.Lex | 42 | 78 / 139 |
| [Club](../2026_12_14_later_split/README.md) | Term.Lex | 18 | 25 / 75 |
| [standard-library-meta](../2026_12_14_tc_instances/README.md) | Tactic.Assumption | 5 | 44 / 75 |
| [Licata HoTT](https://github.com/dlicata335/hott-agda/tree/dccc6507ccd337103e738a113831422f18dd64eb) | functorlogic.ModesMulti | 12 | 10 / 306 |

The last file uses an invocation flag rather than a new rewrite rule
implementation. Set ROOT to `.x/fixtures/git/licata_hott/metatheory`.
Run `ag2o check --jobs 1 --diagnostics compact --rewriting --include "$ROOT" "$ROOT/functorlogic/ModesMulti.agda"`.
Agda 2.8.0 accepted the original file and Lib in an isolated copy with
`agda --no-libraries --without-K --rewriting --double-check -i . functorlogic/ModesMulti.agda`.

## Cubical Categorical Logic

The [project revision](https://github.com/um-catlab/cubical-categorical-logic/tree/add2d472778c51a4b16d781a1ab71c4fae0550a1)
and all 404 of its input files stay fixed. Only the second include
root varies. The other 46 projects contribute 2,918 files.

| Cubical dependency | Checked project files | Additional projects using this dependency |
| --- | ---: | ---: |
| [Manifest v0.9](../2026_12_14_tag_projection/README.md) | 14 | 2,932 |
| [Project CI 2d159b4d](../2026_12_14_tag_projection/checked.txt) | 17 | 2,935 |
| [Upstream f92da774](upstream.txt) | ≥65 | ≥2,983 |
| Union by file path | ≥67 | ≥2,985 |

Both older dependency runs checked every file separately. The CI list
contains every v0.9 success. Two paths on that list are absent from
the upstream list, Categories/More and Foundations/HLevels/More.
The upstream run targeted files whose local dependencies remained
viable after initial failures. It was not a complete sweep. The
[upstream revision](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
fixes the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
in both older versions but also introduces name clashes.

Use the [same command](../2026_12_14_tag_projection/README.md#library-versions)
with a fresh export of the selected dependency. All 65 upstream paths
also passed Agda 2.8.0 separately in a clean copy with both libraries
registered in a private library file. Run from the project directory
with `agda --no-default-libraries --library-file=../libraries -i . FILE`.
Two runs exhausted a 720 MiB Agda heap and passed on retry with
1,800 MiB. Ag2O kept its default limits throughout. Exclude
Cubical/Categories/Presheaf/More.agda, where Agda reported ShadowedModule
and the initial Ag2O build accepted the duplicate PresheafNotation.
The [module scope fix](../2026_12_14_module_clash/README.md) now rejects
that declaration at the same location as Agda.
