# Carrier levels in Kitcat's Kan operations

The original `src/Core/Kan.lagda.md` in Kitcat at
`c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` has SHA-256
`2e7f59fb7b471640f291a5c6356374fe25131734a0d5a587c06c653dc0280cd0`.
Agda 2.8.0 accepted this file in a scratch copy of the package.

```sh
agda --ignore-interfaces --no-default-libraries src/Core/Kan.lagda.md
```

Build `agda-oxide/bin/agx.exe` using Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Use the original package options and the
source directory as `ROOT`. Each command includes imports and starts a
fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Core/Kan.lagda.md"
```

All four modes on the isolated patch series integrated as 4d08f53a checked
173 definitions. Their output matched byte for byte.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.09 | 0.08 | 29032448 | 837310721 |
| Cached | 0.08 | 0.08 | 29032448 | 837204237 |
| Native | 0.08 | 0.08 | 29016064 | 836593702 |
| Projection | 0.09 | 0.08 | 28884992 | 839683061 |

## Equal output

The original stopped at line 279 before the endpoint fix, then at
438 before helper lookup and at 964 before family conversion.
For matched comparisons use reduced files in the same package.
Retain the module directory and change only the module name and
the source slices specified below. Close the Agda fence.

* `KExplicit` keeps lines 1–71 and 266–279. Insert the explicit
  argument `{A = A i}` after both `hcom` and `hfil` at lines 276
  and 279. Compare f5e43eb1 with the preliminary projected instance
  resolution change before and after the endpoint fix.
* `KPrefix` keeps lines 1–437. Compare the branch with display
  support integrated as 7851d826 before and after the family conversion change.

Run in reference mode in A, B, B, A order. The two runs of each
build appear in execution order. Each group had identical output
with 13 definitions for KExplicit and 80 for KPrefix.

| Input | Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | --- | ---: | ---: | ---: |
| KExplicit | A | 0.04, 0.01 | 20922368, 20922368 | 159040183, 127739444 |
| KExplicit | B | 0.01, 0.01 | 20922368, 20938752 | 127877997, 127828294 |
| KExplicit repeat | A | 0.01, 0.01 | 20922368, 20938752 | 127853676, 127854687 |
| KExplicit repeat | B | 0.01, 0.01 | 20922368, 20922368 | 127889884, 127759687 |
| KPrefix | A | 0.03, 0.02 | 22265856, 22167552 | 226731213, 226090488 |
| KPrefix | B | 0.03, 0.02 | 22233088, 22233088 | 226429622, 226053522 |

The first KExplicit process was a timing and instruction outlier.
Average instruction counts differed by less than 0.1% on the repeat
and on KPrefix. These figures support no elapsed-time claim.

## Negative controls

Agda and all four modes agreed on six endpoint controls, five local
family controls and eight display controls. They include mismatches at
each endpoint, an unknown wall, a joined face differing at just one
endpoint, a missing or hidden helper and cycles in either order.
Diagnostics differ for invalid displays. Ag2O refuses to decide those
under fatal warnings. The 135 elaboration, 109 metavariable, 108
instance, 73 copattern and three corresponding differential cases
passed. The display change also passed 104 pragma cases and the
primitive differential. The next blocker for the original
`Core/Trait/Num` at this point was `Core/Transport/Base` line 57.
