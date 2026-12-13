# Checking the result of a truncation proof

[Isolating one declaration](isolation.md) pointed to repeated expansion
of a large index. [Decision 1170](../../../decisions/1170_termination_indices.md)
skips re-evaluation once the result is known to be a datatype application.
Both binaries checked all 93 definitions with byte-identical stdout
and no diagnostics. The complete module is measured here.

| Median of three | Before | After |
| --- | ---: | ---: |
| Elapsed seconds | 14.25 | 3.48 |
| User seconds | 13.98 | 3.41 |
| Peak RSS, bytes | 2,251,800,576 | 532,103,168 |
| Instructions | 153,215,338,876 | 35,522,733,461 |

[Three alternating pairs](pairs.csv) used fresh processes on Apple Silicon
with the workspace OxCaml compiler. Other jobs shared the machine.
The after build changes the termination check alone. The fixture is
agda-unimath at `6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.
From the workspace root run the following command with each binary.

```sh
/usr/bin/time -l ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/agda_unimath/src \
  .x/fixtures/git/agda_unimath/src/foundation/truncations.lagda.md
```

| Build | SHA-256 |
| --- | --- |
| Before | `5da7200131e20ed5173459288ae6fd83e0c9cea22b94de15c5f08d2e2cc11f2b` |
| After | `1465aab9e8c658aa3263dd942728daa74ae8d8ce270cecad6b0e9a50f461e403` |
