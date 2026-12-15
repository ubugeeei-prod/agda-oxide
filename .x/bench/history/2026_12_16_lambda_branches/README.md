# Constructor choices in pattern lambdas

[Decision 2105](../../../decisions/2105_lambda_branches.md) · [One additional root](additions.txt)

The [Graded Type Theory ledger](../2026_12_15_graded_booleans/README.md)
contains 287 of 472 files. The new entry brings that set to 288 of 472.
Each check used Graded Type Theory `fbe73619` and the standard library
`2a5a0dec`. Agda 2.8.0 accepted the original root using the
[private library list](../2026_12_15_substitution_conversion/README.md#original-sources).

Use the development build of `159f9049` and then apply the pattern
lambda change from `6c8e1c3a`. Run each root in its own process. Set `GTT` and
`STDLIB` to the pinned repository roots.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$GTT" --include "$STDLIB/src" "$GTT/$ROOT.agda"
```

With `ROOT=Graded/Usage/Properties/Zero-one`, the baseline reference
run reports an ambiguous constructor at line 222, column 13. The
candidate checks 1,351 definitions with byte-identical output across
the reference, cached, native and projection evaluators. The colocated
`declaration_lambdas.agda` also passes all four modes with 56
definitions and Agda 2.8.0 with `--no-libraries --double-check`.

## Same-output control

For `ROOT=Graded/Usage/Inversion`, use the reference evaluator under
`/usr/bin/time -lp` with OxCaml 5.4.0+ox, Dune 3.22.2 and macOS arm64.
The four fresh processes below checked 1,208 definitions and printed
identical output.

| Build in execution order | Elapsed s | User s | Peak RSS in bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 3.42 | 2.95 | 411,582,464 | 20,009,537,359 |
| Candidate | 3.14 | 2.83 | 411,287,552 | 19,923,738,506 |
| Candidate | 3.16 | 2.78 | 411,942,912 | 19,935,917,127 |
| Baseline | 3.09 | 2.77 | 411,582,464 | 19,940,634,776 |

The two candidates lie inside the baseline range for elapsed and user
time. The larger candidate RSS is 360,448 bytes over the baseline.
Concurrent workloads varied during the run. These measurements support
a correctness change and give no reliable evidence of a speedup.
