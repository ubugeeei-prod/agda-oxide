# 1231. Interpret as at the end of an import

Agda 2.8.0's `Agda/Syntax/Parser/Parser.y` (Open and OpenArgs, lines
1454–1535) parses arguments before splitting off an alias. An ordinary
`open` consumes every atom. For imports only, the penultimate atom must
be the unqualified identifier `as` for the last atom to name the module.
This matters for a binder called `as`, including `open R _ as` in a
where block and `let open R as in ...`.

Use the reverse list already built by the parser to inspect the final
pair in constant time before one reversal. There is no speculative
reparse. A simple alias at a layout boundary can be read directly,
avoiding two temporary nodes and their list cells. The lookahead is
bounded by two positions and respects layout. Other targets, including
those before directives, go through the ordinary atom parser. Preserve
the explicit alias marker for `as _` and import warning locations.

## Evidence on 1701a99b

The five parser test suites passed 95 cases plus formatting. The safe
local-open identity in `parse.agda` passed Agda 2.8.0 with double checking
and the changed checker (41 definitions). Seven previously failing
standalone examples now agree with Agda, covering where and let opens,
two ordinary arguments named `as`, a final import argument with and
without a directive, and an applied import with a named or anonymous
alias. Four unchanged positives and four rejections (unbound arguments,
excess arguments, and a plain import lacking an alias after instantiation)
also agree on the verdict. For malformed targets `as (x)` and `as X.Y`,
Agda warns with IllformedAsClause. This parser still rejects those forms.
A warning-preserving representation is outside this change.

Parsing the pinned Graded/Modality/Instances/Nat-plus-infinity.agda now
passes line 1616 and yields 193 top-level declarations. The subsequent package check still fails at
`Definition/Untyped.agda:1147` on a reflexive equation without K.
It does not count toward package coverage.

## Parser cost

Pinned OxCaml native build. Reuse one scanned token owner for 75 calls
of Parse.parse, retain each result through Sys.opaque_identity, and
measure process CPU seconds and allocated bytes after a warmup and full
major collection. The input repeats the following four lines 1,000 times.

```agda
open R _ x using (out)
open import A.B using (f)
import M x as N
open import Q as L
```

Each variant produced 4,000 declarations and the same bounded structural
hash (846253140). The first implementation built nodes for every alias
and raised allocation from 1,428,201 to 1,652,201 bytes per parse. The
selected version restores 1,428,201 bytes. Five paired samples follow.

| Before (s) | After (s) |
| ---: | ---: |
| 0.175188 | 0.181193 |
| 0.175109 | 0.180223 |
| 0.174241 | 0.180128 |
| 0.173838 | 0.181534 |
| 0.175527 | 0.180334 |

Median CPU cost increased by 3.0% on this import-heavy input. The
additional work disambiguates a contextual name even at the end of a
layout item. The changed parser spent 0.164 seconds on 75 parses of the
graded source. The original failed, so that time has no comparable
baseline.
