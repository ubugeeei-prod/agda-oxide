# Live transport bounds during a reduction

[Two additions](additions.txt) to the [826 previous roots](../2026_12_16_unit_group/checked.txt)
give a cumulative [828 of 1,257 upstream Cubical modules](checked.txt)
(65.87%). Both originals are in Cubical/Algebra/Group at
f92da774dd687f717fd0db4e095768e1b73c7a8f.

| File | Definitions per mode | SHA-256 |
| --- | ---: | --- |
| Exact.agda | 24 | 284fd36e39db355e618766dade51b8c5baf5f04f9f9953e026504ea457bae453 |
| Five.agda | 135 | e41961e1db3f738084dda23483aa0d39e6e1c7a03f26aad657dc314ad7c4319d |

Agda 2.8.0 accepted both with `agda --no-default-libraries` in a
private copy. The previous local reference checker exhausted its
default budget on both. The [eight checks](integration.tsv) each
ran from the library root in a fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --eval-mode "$MODE" "$FILE"
```

## Equal-output comparison

Use the [unit group protocol](../2026_12_16_unit_group/README.md)
on the shared M5 Pro with OxCaml 5.4.0+ox release builds. Compare
third (the checker in 59d5f2a4d) with borrow (the same checker plus
[2272](../../../decisions/2272_reduction_bounds.md)).
To compare completed checks of Exact, set `--max-steps 112000000`
for that input in both builds. The extended runs do not contribute
to coverage. Leave the other five budgets unchanged.

All [24 processes](runs.tsv) exited successfully with identical
reports per input. Compare arithmetic means of two processes per build.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| Exact | −2.62% | +1.64% | −2.64% | −5.69% |
| GroupPath | −3.60% | +0.78% | −2.80% | −7.96% |
| gp158 | −1.66% | +0.27% | −3.71% | −6.38% |
| OrderedPair | 0.00% | −0.13% | 0.00% | −7.14% |
| Sigma | +0.35% | +0.33% | +0.45% | +3.16% |
| Sum | +0.20% | +0.24% | −2.12% | −9.24% |

Peak memory increased on both full group checks. The smaller
controls show mixed results under concurrent load.
