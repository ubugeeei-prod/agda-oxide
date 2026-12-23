# Inspect deferred calls exposed by one solution

Release A (a8d93bd0d) and B (the [change](../../../decisions/3800_inspect_solved_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
Both builds precede the [neighbor comparison](../../../decisions/3799_equal_neighbors.md).
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.8600 and 1.8400 seconds
of user CPU. Maximum resident sizes were 204947456 and 204881920
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.3975
and 3.3800 seconds with peak resident sizes of 277463040 and 275283968 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.8300 and 1.8400 seconds
with peak resident sizes of 204128256 and 204980224 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.3300 and 3.2250 seconds
with peak resident sizes of 275824640 and 275185664 bytes.

User CPU changed by -1.1% and 0.5% for Substitution, and by
-0.5% and -3.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Pisano periods

Run each release once on the unmodified agda-unimath root at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

```sh
dir=.x/fixtures/git/agda_unimath/src
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact --include "$dir" \
  "$dir/elementary-number-theory/pisano-periods.lagda.md"
```

| Build | Location | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A | 231:34 | 231.37 | 83.58 | 852,508,672 | 663,288,411,334 |
| B | 250:15 | 264.90 | 112.52 | 3,393,437,696 | 846,811,506,061 |

Both processes exited 3. B reached the final proof and used nearly
four times the resident memory of A. The lengths of the checked
prefixes differ. Neither run contributes to coverage.

To compare the same work, copy the pinned src directory and
agda-unimath.agda-lib into a separate directory per build. Keep
lines 1 through 226 of the copy of pisano-periods.lagda.md and
append a line with three backticks to close the Agda block. Use
the command above with the corresponding copy of src. The two
copies have SHA-256
`fe7ebd333e79e8baec3572a489d5fce34be4b41d87161c9dc00ebb873f38a083`
for that file. Both checked 18 definitions.

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 128.07 | 72.69 | 864,550,912 | 617,984,944,629 |
| B | 128.13 | 72.97 | 866,172,928 | 617,960,406,914 |

The two checks ran concurrently. This shorter input does not show
the large increase in peak memory seen on the full file. It omits
both the nonzero and the divisibility proofs.
