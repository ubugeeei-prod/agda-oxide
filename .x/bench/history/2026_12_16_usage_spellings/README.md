# Fatal usage warnings on Cubical Mini imports

At `fba95bc9622375fa5920851f13e7492f1adaf36e` in Cubical Mini the SHA-256
of `src/Data/Reflection/Abs.agda` is
`d5b428d7bafe4a93e960adefcb4179730338d3197fbae9c8ea52326a13df85ee`.
Agda 2.8.0 accepted it in a fresh copy of the package with
`agda --no-default-libraries src/Data/Reflection/Abs.agda`.

Both builds used pinned OxCaml 5.4.0+ox and the shared Apple M2 Max.
The baseline was 14dac533 with the pending reversed-interval change
subsequently integrated in 0d76aa22. Use the original package's
`src` as `ROOT`, library flags and default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --eval-mode "$MODE" \
  --diagnostics compact --include "$ROOT" "$ROOT/Data/Reflection/Abs.agda"
```

The original refused the Reflection import at 8:1. The patch checked
two definitions with byte-identical output across all modes.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.18 | 0.17 | 34717696 | 1752090077 |
| Cached | 0.18 | 0.17 | 34750464 | 1752668772 |
| Native | 0.18 | 0.17 | 34717696 | 1752702110 |
| Projection | 0.18 | 0.17 | 34406400 | 1753845832 |

Compare equal work using `Data/Reflection/Meta.agda` in reference
mode. This pure re-export already passed. Each process checks the
transitive imports, including 14 warnings from Float and two from
Reflection. All 12 results in [three ABBA groups](samples.tsv)
reported zero local definitions identically.

| Median | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| Baseline | 0.01 | 16777216 | 79506066.5 |
| Patch | 0.01 | 16703488 | 80851617.5 |

A repeated scalar scan used 87.40 million median instructions against
79.99 million before the change. Checking each owner once reduced this
to 83.69 million against 79.42 million. The final version also uses
`Scan.swar`. It retains a 1.7% instruction cost for the stronger
decision. These runs are too short to infer wall-time improvements.

Three positive and seven negative controls agreed with pinned Agda
using `--no-libraries --double-check --ignore-interfaces` and all four
local modes. Controls include direct and transitive imports, a
qualified use outside an open selection, renaming locally and in a
relay, nested warnings, operators and notation. Agda points to the
actual use. Ag2O still refuses at the import in the negative cases.

Lint and the checker suite passed, including 11 import cases and
nine checked-cache cases. The 112 pragma, 136 elaboration and 15
interface cases passed, along with both differentials.
