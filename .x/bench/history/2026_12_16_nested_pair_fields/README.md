# Inference after splitting nested pairs

[Decision 2237](../../../decisions/2237_nested_pair_fields.md) · [New path](additions.txt) · [All 48 process measurements](samples.tsv)

## Package checks

Use the clean TypeTopology revision `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.
From its root, Agda 2.8.0 accepted the original with the package flags.

```sh
agda --safe --without-K --no-default-libraries --ignore-interfaces --double-check source/Field/Axioms.lagda
```

Build `agda-oxide/bin/agx.exe` with OxCaml 5.4.0+ox on `5040581c0` and
with the isolated change. Use a fresh process per check and one job.
For the eight measured pairs per source, alternate which binary goes
first. The first row of each pair in the TSV ran first.

```sh
root=.x/fixtures/git/type_topology/source
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact \
  --eval-mode reference --include "$root" "$root/$input.lagda"
```

Medians across the eight pairs on the shared arm64 host follow.

| Source | Build | Wall s | User s | Instructions | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| UF/Sets | baseline | 0.075 | 0.060 | 529,875,499.5 | 27,885,568 |
| UF/Sets | candidate | 0.070 | 0.060 | 530,945,786 | 27,852,800 |
| UF/Pullback | baseline | 0.705 | 0.630 | 5,120,351,702.5 | 82,894,848 |
| UF/Pullback | candidate | 0.685 | 0.620 | 5,108,559,572.5 | 82,919,424 |
| Field/Axioms | rejected | 0.090 | 0.070 | 659,184,051 | 29,089,792 |
| Field/Axioms | checked | 0.130 | 0.105 | 1,018,634,478 | 37,953,536 |

Both controls retained identical output, diagnostics and exit status on
every pair, with 21 and 71 definitions respectively. Median instructions
rose 0.20% on Sets and fell 0.23% on Pullback. Median Pullback peak RSS
rose 24,576 bytes. The short timings vary with host load.

Field/Axioms previously stopped at 77:77. Completing its 25 definitions
took 54.53% more instructions than stopping early. The first successful
run took 1.15 seconds wall time. Its different result makes it unsuitable
as an equal-work performance control. Reference, cached, projection and
native all accept the original at default settings and at 149,183 steps.
All four return a resource diagnostic and exit 3 at 149,182 steps.

## Allocation

Construct the binary eta record and operand cells once as in the
[native test](../../../../agda-oxide/semantics/core/rename/rename_inverse_test.ml).
Measure `Gc.allocated_bytes` around 100,000 calls to `Rename.invert` on
one prebuilt argument spine through `Sys.opaque_identity`. Consume each
borrowed result immediately by counting successes. The right chain of
depth zero is variable zero. Prepend variable n to the previous chain
with the pair constructor for each n from one to the requested depth.

| Input | Old successes | New successes | Bytes before | Bytes after |
| --- | ---: | ---: | ---: | ---: |
| One variable | 100,000 | 100,000 | 80 | 80 |
| Depth 1 | 100,000 | 100,000 | 80 | 80 |
| Depth 2 | 100,000 | 100,000 | 80 | 80 |
| Depth 3 | 0 | 100,000 | 80 | 80 |
| Depth 16 | 0 | 100,000 | 80 | 80 |
| Repeated inner variable | 0 | 0 | 80 | 80 |
| Projected inner variable | 0 | 0 | 80 | 80 |

This measures the borrowed inverse only. Constructing a solution still
allocates a term node for each retained projection.
