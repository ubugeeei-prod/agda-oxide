# Blocked family indices

[Decision 2221](../../../decisions/2221_blocked_family_indices.md)

Agda 2.8.0 accepted Equality's original `src/H-level/Closure.agda` with
`--no-libraries --no-import-sorts --erasure --hidden-argument-puns
--warning=noUnsupportedIndexedMatch -i src`. With the
[sealed signature change](../2026_12_16_local_signature_levels/README.md)
and the application change, Ag2O checked 584 definitions in reference,
cached, native and projection modes. `Equivalence-relation.agda` and
`Excluded-middle.agda` also passed in reference mode and upstream.

## Equivalent control

Run the pinned development build on macOS arm64 with `/usr/bin/time -lp`
and `check --jobs 1 --diagnostics compact --eval-mode reference`, including
only the fixture's `src`, on `src/H-level.agda`. A includes the sealed
signature change. B adds the argument order change. All eight runs
produced byte-identical successful output for 344 definitions.

Median wall time was unchanged at 1.34 s. Median user time rose from
1.31 to 1.315 s, peak RSS rose 0.063% and retired instructions rose
0.004%. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 1.35 | 1.31 | 143163392 | 14975228533 |
| B | 1.34 | 1.31 | 143081472 | 14966850699 |
| B | 1.34 | 1.32 | 142852096 | 14974976791 |
| A | 1.32 | 1.30 | 143474688 | 14963331511 |
| B | 1.33 | 1.30 | 143458304 | 14980081888 |
| A | 1.34 | 1.31 | 142770176 | 14980233627 |
| A | 1.34 | 1.31 | 142901248 | 14968638314 |
| B | 1.46 | 1.37 | 143163392 | 14970092222 |
