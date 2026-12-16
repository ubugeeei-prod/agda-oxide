# Kitcat OneTwist

[Decision 2162](../../../decisions/2162_named_field_binders.md) covers
the record prefix and the local definition.

## Original source

Use [Kitcat at c8711ce5d28b](https://github.com/biocini/kitcat/tree/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37)
with its `kitcat.agda-lib` and original `src` tree. The source and
library files in the separate Agda checkout matched byte for byte.
From the package directory use the following commands.

```
agda --no-default-libraries src/Bb/OneTwist/Base.lagda.md +RTS -M3400M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Bb/OneTwist/Base.lagda.md
```

Agda 2.8.0 accepted this source. Adding `--double-check --ignore-interfaces`
stopped in the dependency `Core/Sub.lagda.md` at 24.27 with
`RelevanceMismatch`, also seen in the
[base module checks](../2026_12_16_kitcat_base/README.md).

The baseline rejected the signature of `act-π` at 71.3. Checking
named binders moved all four modes to the open local body at 121.15.
Scoping inline marks still left this body unsupported. After inspecting
the constructor head only when known, all modes printed the same
73-definition success. The initial reference run had higher wall time
than subsequent checks. The runs cannot rank evaluators.

| Mode | Wall seconds | User seconds | Peak RSS in bytes |
| --- | ---: | ---: | ---: |
| reference | 2.59 | 0.10 | 29376512 |
| cached | 0.17 | 0.10 | 29458432 |
| native | 0.13 | 0.10 | 29294592 |
| projection | 0.14 | 0.09 | 29540352 |

Before the transport display change, `Models` and `Cancel` stopped in
`Core/Transport/Base.lagda.md` at 57.1 on an undecided
`UselessPragma` warning. Neither importer contributes to this result.

## Controls

Agda 2.8.0 `--no-libraries --double-check --ignore-interfaces` and
all four modes agreed on 18 small sources across the two changes.

- Four record clauses passed, covering identical and renamed binders,
  an underscore and a later instance argument. Nine failed, covering
  an unknown label, wrong visibility, nesting, a duplicate label,
  two constructor patterns, an unbound label in the body, a wrong
  result and a wrong equality.
- Two local holes solved by their uses passed, one at a variable
  and one at a non-eta constructor. An unused hole, conflicting
  constraints and an explicit constructor with `--exact-split -Werror`
  failed. The last still reported `InlineNoExactSplit`.

The native pragmas, records and head records executables passed
155 named cases including differential checks.

## Equivalent results

Build `agda-oxide/bin/ag2o.exe` with OxCaml 5.4.0+ox, four Dune
jobs, macOS arm64, Apple M2 Max. A is `4d08f53a`, B adds named
binders, C includes scoped constructor marks from `0339ea43`, and D
also handles open goals. Repeat the Ag2O command in reference mode
on `Core/Trait/Quiver.lagda.md` (41 definitions) and
`Core/Kan.lagda.md` (173 definitions). Run each process separately
with `/usr/bin/time -lp`. Standard output matched byte for byte
within each comparison.

| Input | Order | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | --- | --- | --- | --- | --- |
| Quiver | ABBA | 0.01 0.01 0.01 0.01 | 0.01 0.01 0.01 0.01 | 21004288 21020672 21020672 21004288 | 125232268 123745246 123388828 123280778 |
| Kan | ABBA | 0.09 0.09 0.09 0.09 | 0.08 0.08 0.08 0.08 | 29147136 29147136 29147136 29097984 | 842498738 839394675 839183535 838359830 |
| Quiver | CDDC | 0.02 0.02 0.02 0.02 | 0.01 0.01 0.01 0.01 | 21069824 21118976 21037056 21004288 | 125183037 123885646 125067185 123365538 |
| Kan | CDDC | 0.11 0.12 0.11 0.12 | 0.09 0.10 0.10 0.10 | 29065216 29261824 29147136 29097984 | 836584579 837135805 836746554 837805356 |

Mean instructions changed by −0.55% and −0.14% for named binders,
then +0.16% and −0.03% for open goals. Each comparison saw a small
increase in mean peak RSS. These short samples do not establish a
speedup.
