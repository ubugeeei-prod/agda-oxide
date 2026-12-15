# Share the sandbox for a fixture's dump checks

The lossless, HIR, and CLIF checks for an owned fixture read the same
source and imports. Give them one Dune sandbox that also contains their
three snapshot dependencies. Each mode still runs the same independent
command and checks its own snapshot. A snapshot change reruns the three
checks for that fixture.

## Measurement

With Dune 3.22.2 and the pinned OxCaml compiler on an Apple M5 Pro, build
the verifier, generated rules, dump runner, and ag2o before timing
`dune build -j 6 --no-buffer --force --cache=disabled @.x/fixtures/dumps/runtest`.
Use the source and fixture inventory at `eeedd83a1` for both versions.
Enable named test output and collect a Dune trace for each sample.

| Pair | Order | Wall seconds | User seconds | System seconds | Sandboxes |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Original first | 44.12 | 35.66 | 133.40 | 4,200 |
| 1 | Grouped second | 28.37 | 32.76 | 85.66 | 1,400 |
| 2 | Grouped first | 40.34 | 34.82 | 99.25 | 1,400 |
| 2 | Original second | 60.07 | 37.05 | 179.99 | 4,200 |

All four runs execute the same 4,200 dump argument vectors and compare
the same snapshots. Their exit statuses and named test reports agree.
Mean elapsed time falls from 52.095 s to 34.355 s in these pairs. The
sandbox count falls by 2,800 with the Dune job limit held at six.

## Failure behavior

Take the generated original and grouped rules for `identity.agda` into
separate disposable Dune roots. With both one and six Dune jobs, corrupt
each of its three snapshots in turn and force all three checks. In all
twelve trials Dune exits 1, the corrupted mode exits 2 and reports the
specific snapshot mismatch in stderr, and each of the two sibling modes
exits 0 and reports its passing case. The fixture rule unit tests and
formatting checks also pass.
