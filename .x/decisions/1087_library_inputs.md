# Exercise four more Agda libraries

Pin the sources and their license digests in the [manifest](../fixtures/manifest.json).
Include every tracked regular Agda source under each stated library root,
including the two literate Graded Type Theory files and all of Kitcat.

| Project | Root | Files | Agda 2.8.0 smoke input |
| --- | --- | ---: | --- |
| [Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/tree/fbe73619ae020bee2ca5caabf97903d1eef5df7d) | `.` | 472 | `Tools/Unit.agda` |
| [Kitcat](https://github.com/biocini/kitcat/tree/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37) | `src` | 360 | `src/Core/Base.lagda.md` |
| [Equality](https://github.com/nad/equality/tree/efb85fca746f2164fd345c0ef3345f0167980d3f) | `src` | 203 | `src/Prelude.agda` |
| [Cubical Categorical Logic](https://github.com/um-catlab/cubical-categorical-logic/tree/add2d472778c51a4b16d781a1ab71c4fae0550a1) | `.` | 404 | `Cubical/Categories/LocallySmall/Variables/Base.agda` |

Graded Type Theory and Equality use the shared standard library v2.4.
Choose revisions for Agda 2.8.0. Applying library-specific flags globally
can affect dependencies. In particular, the `Tools/Level.agda` smoke
check failed when hidden argument puns also applied to the standard
library. The corpus runner reads options per library.

Kitcat uses builtins. Cubical Categorical Logic uses our Cubical v0.9
pin, which differs from its CI revision. Its `Cubical/Data/Sum/More.agda`
also passed upstream with that dependency. Keep failures from differences
in dependencies visible. The entrypoints passed Agda 2.8.0 with the
manifest flags and include roots. Full-project compatibility is open.
