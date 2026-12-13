# Add three type theory projects to the Agda corpus

[Decision 1060](1060_project_fixtures.md) used a GitHub star threshold for
the first search. Add three smaller projects that exercise conversion,
substitution and normalization on independent formalizations. Count every
tracked regular `.agda` file under the roots in the
[manifest](../fixtures/manifest.json). None of the three pins has literate
Agda files.

| Pinned source | Root | Files | Agda 2.8.0 smoke check |
| --- | --- | ---: | --- |
| [Logical relation for MLTT](https://github.com/mr-ohman/logrel-mltt/tree/9d6e290064962a1987c9e1a131c2fb967d6ef928) | `.` | 94 | `Tools/Empty.agda` |
| [System Fω](https://github.com/ollef/system-f-omega-agda/tree/3cd539d785f20063daefc7077ab2ec52ef27de60) | `.` | 17 | `SystemF.agda` |
| [Mechanizations of Type Theories](https://github.com/HuStmpHrrr/mech-type-theories/tree/152aaa5f5f913c1cf7d04167b4f3f7872edc8ca8) | `src` | 227 | `src/Lib.agda` |

Use the corpus standard library v2.4 for both MLTT and Mechanizations of
Type Theories. The latter's README specifies v2.3 and its tree pins a
nested standard library. Leave that nested checkout uninitialized and
supply the shared include path explicitly. The project roots exclude
dependency files. A failure caused by this version difference remains
visible in the corpus.

System Fω supplies its own prelude. Checking its entrypoint visits all 17
sources. The other two entrypoints test the dependency boundary. Keep the
338-file inventory separate from the counts accepted by each checker.

Agda 2.8.0 accepted all three entrypoints with `--no-libraries` and the
manifest include paths. The standard library emitted indexed pattern
matching warnings during the `Lib.agda` check. The fixture audit verified
the revisions and notices of all 48 repositories.
