# Reject three published proofs of falsity

Agda's tracker labels reports of inconsistency `false`. We extracted 119
code blocks from 98 of these issues, from every release, and ran them
through Ag2O. It accepted 16. Reading those sources showed three holes.
Agda 2.8.0 has them too, and 2.9.0 fixes them.

| Report | Hole | Options |
| --- | --- | --- |
| [8564](https://github.com/agda/agda/issues/8564) | positivity ignored an argument beyond those a function's type names | none |
| [8695](https://github.com/agda/agda/issues/8695) | the cycle rule looked through constructors of higher inductive types | `--cubical --safe` |
| [8453](https://github.com/agda/agda/issues/8453) | `BUILTIN SIGMA` did not check the types of the fields | none |

The first two give a closed term of the empty type. An argument that the
occurrence graph does not know now counts as used in arbitrary ways. The
cycle rule stops at any datatype with a path constructor, read from the
evaluated target so that an alias cannot hide the path. `SIGMA` compares
the constructor's type with the pair that `primStringUncons` builds.

This departs from Agda 2.8.0, which accepts these programs. Soundness takes
precedence over the [coverage goal](3579_agda_accepted_coverage.md).

`index_cycles.agda` proves that a term of an ordinary tree type is never a
proper part of itself. It also builds a solution of the cyclic equation
from one path below an ordinary constructor. It does not verify the OCaml.

A rejected block is weak evidence, since some depend on missing imports or
older syntax. Open reports about sized types and about univalence with
`--without-K` remain accepted, as in Agda. Which of the rejected blocks
fail for the intended reason?
