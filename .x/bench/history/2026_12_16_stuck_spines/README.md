# Borrow the application spine of a stuck call

[Decision 2281](../../../decisions/2281_stuck_spines.md) removes the
second allocation of an identical spine for a short partial or blocked
call. The [additions](additions.txt) extend the
[829 previous roots](../2026_12_16_expression_calls/checked.txt).
The [cumulative lower bound](checked.txt) is 835 of 1,257 (66.43%).
Each addition was checked as a separate input with the default 100 million
steps. The import-only AbGroup module checks its dependencies and
declares no definitions of its own.

Use the unmodified Cubical checkout at
f92da774dd687f717fd0db4e095768e1b73c7a8f. Agda 2.8.0 accepted each
input with `agda --no-default-libraries` in a private copy.
The [integration measurements](integration.tsv) use a fresh release
checker for each file and mode on an M5 Pro.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --eval-mode "$MODE" "$FILE"
```

## Equal-output comparison

Compare 37c2aacdb (`khead`) with its evaluator plus the spine change
(`krelease`), built with OxCaml 5.4.0+ox before the concurrent change
to unreachable clauses. All [24 runs](runs.tsv) matched stdout per
input under the [ABBA protocol](../2026_12_16_group_path/README.md).
Use the default reference mode. Only the ZAction comparison required
`--max-steps 115000000` to complete on both builds. Those extended
runs do not count toward coverage.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| act (ZAction) | −6.98% | −10.26% | −7.80% | −11.48% |
| full (GroupPath) | −10.13% | −7.87% | −9.29% | −5.67% |
| mod (IntMod) | −5.74% | −7.84% | +8.05% | +14.42% |
| OrderedPair | −0.59% | −2.49% | −1.68% | −2.40% |
| Sum | −1.69% | −3.53% | −3.20% | −3.08% |
| Sigma | −0.83% | −2.23% | −3.20% | −5.30% |

Each percentage compares arithmetic means of two fresh processes
per build. IntMod took longer despite lower instruction counts and
peak memory. The machine was shared. Baseline IntMod wall times
ranged from 16.12 to 22.38 seconds.
