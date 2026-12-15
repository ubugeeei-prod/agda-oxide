# Live splits in erased cubical mode

[Decision 2143](../../../decisions/2143_erased_cubical_splits.md)

## Kitcat and controls

Ag2O `ae1f45e9` rejected the two splits at 20:11 and 29:12 respectively
in Kitcat `c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37`. Agda 2.8.0 and
`d0e918d6` accepted both original files with the package flags. Use
`agda --no-default-libraries --double-check src/FILE` and
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include src src/FILE`.
Reference, cached, native and projection gave identical counts.

| File under src | Definitions |
| --- | ---: |
| HData/Circle/Base.lagda.md | 3 |
| HData/Join/Base.lagda.md | 4 |

Check each [line split case](../../../../agda-oxide/semantics/elab/datatypes/datatype_erasure_test.ml)
in a module with its own filename, the test options and
`agda --double-check --no-libraries`. All four modes and Agda accepted
the reversed interval with swapped points and the erased payload
returned to an erased field. They rejected the incorrect orientation,
missing edge clause, live use of an erased field and matching an erased
argument to return the live coordinate. A whole erased path constructor
was accepted by Agda and remains unsupported by Ag2O.

The [cache test](../../../../agda-oxide/semantics/check/check_cache_test.ml)
checks a live circle in an erased cubical provider. Both the serial and
shared caches reuse the third check, invalidate after changing only the
provider's mode to full cubical and reject the live split. Agda reports
`DefinitionIsErased` on that mixed example. Ag2O stops at the split.
`dune runtest agda-oxide/semantics/check` passed. Native datatype,
positivity, elaborator and clause tests passed 91, 4, 132 and 47 cases
respectively, plus four differentials.

## Equal results

Use OxCaml 5.4.0+ox. Save this source as `cost_split.agda` and repeat the
last three lines with `N` from zero through 1,999. Both builds checked
2,003 definitions. The existing full cubical path exercises the same
split entry point.

```agda
{-# OPTIONS --safe --cubical --erasure #-}
module cost_split where
open import Agda.Builtin.Cubical.Path using (_≡_)
data C : Set where
  pt : C
  loop : pt ≡ pt
fN : C → C
fN pt = pt
fN (loop i) = loop i
```

Use fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference cost_split.agda`.
A preliminary run with 320 functions took 0.46 s on the first invocation
and 0.01 s on the other three. The table uses the larger source after
that warmup.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| ae1f45e9 | 0.04 | 0.04 | 26902528 | 462603724 |
| d0e918d6 | 0.04 | 0.04 | 26902528 | 462677800 |
| d0e918d6 | 0.04 | 0.04 | 26886144 | 462173759 |
| ae1f45e9 | 0.04 | 0.04 | 26935296 | 462022186 |

Mean retired instructions increased 0.024% and mean peak RSS fell
0.091%. Both changes were small relative to the variation between runs.
