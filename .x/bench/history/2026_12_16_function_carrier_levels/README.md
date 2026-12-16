# Function carriers in bound instance trials

Cubical Mini at `fba95bc9622375fa5920851f13e7492f1adaf36e`
supplied `src/Data/Acc/Base.agda`, SHA-256
`6a353fe6ef8674ddb388d587880dc6513fb83e6a584b8c52af9bb796515784c3`.
Agda 2.8.0 accepted it in a fresh package copy.

```sh
agda --no-default-libraries src/Data/Acc/Base.agda +RTS -M4000M -RTS
```

Build `agda-oxide/bin/agx.exe` with Dune and pinned OxCaml 5.4.0+ox on
the shared Apple M2 Max. Use the original `src` directory as `ROOT`.
Each invocation starts a fresh process and checks imports using the
package flags and default step limit.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/$f"
```

Before the change, de966333 failed at 18:26 looking for an implication
instance. Inferring the constituent levels only after a join blocked
checked all 22 definitions but rejected a reduced example combining
shared and independent levels. Checking both constituents whenever the
trial made progress fixed that example. All final outputs for
`Data/Acc/Base.agda` were byte-identical.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.18 | 0.17 | 34160640 | 1757078171 |
| Cached | 0.18 | 0.17 | 34160640 | 1750349094 |
| Native | 0.18 | 0.17 | 34275328 | 1750431677 |
| Projection | 0.18 | 0.17 | 34029568 | 1753435908 |

For equal work run `Foundations/Base.agda` in reference mode on
de966333 before (A) and after (B) the two trial changes in A, B, B, A
order. All outputs were byte-identical with 124 definitions.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.18, 0.18 | 34373632, 34373632 | 1716238593, 1715955600 |
| B | 0.18, 0.17 | 33980416, 33980416 | 1711581222, 1710725827 |

Mean instruction counts differed by less than 0.3%. These runs do not
establish a speedup. Four valid and three invalid isolated signatures
agreed with Agda 2.8.0 `--no-libraries --double-check` across all four
modes. Missing, ambiguous and shared-level-only candidates still fail.
The lint target, 111 instance tests, 136 elaboration tests and the
interval differential passed. Agda double-checked
`instances_trials.agda` and Ag2O checked its 171 definitions in
reference mode.
