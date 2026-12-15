# Indexed and constant families in instance search

[Decision 2102](../../../decisions/2102_instance_indices.md)

With stdlib-classes `a21d7b5e` and standard library `2a5a0dec`,
`159f9049` retains Semigroup-× and Semigroup-∃Vec at Class.Null:29.
The candidate with the trial change in `619dfba0` accepted both
original inputs with the default limits. Set c to the classes root
and s to the standard library source directory.

```sh
ag2o check --jobs 1 --diagnostics compact --safe --eval-mode "$mode" \
  --include "$c" --include "$s" "$c/$file"
```

| File | Definitions | Reference s | Cached s | Native s | Projection s |
| --- | ---: | ---: | ---: | ---: | ---: |
| Class/Null.agda | 22 | 10.41 | 15.26 | 17.42 | 17.74 |
| standard-library-classes.agda | 0 | 8.12 | 19.46 | 17.32 | 17.65 |

The aggregate imports its definitions. Its successful check has
no local definitions. The focused instance suite passed 100 cases.
Agda 2.8.0 with `--no-libraries --double-check` agreed with all
four modes on a reduced proof distinguishing the two instances,
a wrong result, a missing instance and two competing witnesses.

## Equivalent workload

Repeat the command on Test/Measurable.agda in reference mode with
`/usr/bin/time -lp` on macOS arm64 and the pinned OxCaml development
compiler. A is `159f9049`. B is `63f04a54` plus the trial change.
The intervening changes include reflection, so this comparison
does not isolate the cost of the guard. Each run checked the same
eight definitions. Under parallel builds mean elapsed time increased
30.89%, user CPU time increased 3.12%, peak RSS decreased 0.02% and
retired instructions increased 0.06%.

| Build | Elapsed s | User s | Maximum RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 13.16 | 6.36 | 305070080 | 43322067011 |
| B | 17.58 | 6.65 | 305266688 | 43363086198 |
| B | 19.33 | 6.58 | 304889856 | 43277090946 |
| A | 15.04 | 6.47 | 305184768 | 43262695511 |
