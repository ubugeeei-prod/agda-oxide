# Conversion without a path builtin

After [sharing repeated comparisons](../../../decisions/1073_conversion_scope.md),
agx checks all 93 definitions in the original
agda-unimath foundation.truncations under the default 100 million
step limit. The [previous version](../2026_12_13_index_transport/README.md#level-inference)
exhausted this budget. Agda 2.8.0 accepted the module with --double-check
and --no-default-libraries using the project descriptor.
UF.Size in TypeTopology still reached the default limit.

## Equal-output control

On Apple Silicon macOS, run both dev executables with the same
explicit allowance to let the earlier version finish. Alternate
the order between rounds. All [three pairs](pairs.csv) returned
success with identical output. Other project checks ran concurrently.

```sh
root=.x/fixtures/git/agda_unimath/src
/usr/bin/time -lp "$agx" check --max-steps 180000000 --jobs 1 \
  --eval-mode reference --diagnostics compact --include "$root" \
  "$root/foundation/truncations.lagda.md"
```

| Medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 3e4cc94b | 34.21 | 33.67 | 2,159,132,672 | 346,287,230,889 |
| Shared conversion scope | 14.28 | 13.93 | 2,163,769,344 | 144,199,223,026 |

Elapsed time fell by 58% on this input. Peak RSS increased by
0.2%. Without --max-steps, the new version also returned the same
success line in reference mode (17.04 s, 15.64 s user CPU) and in
native, cached and projection modes.
These are individual input checks. The 40-project coverage table
continues to report the most recent complete run.
