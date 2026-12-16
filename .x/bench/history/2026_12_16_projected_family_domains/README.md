# Recover the universe of a projected family domain

[Decision 2223](../../../decisions/2223_projected_family_domains.md) · [Samples](samples.tsv)

Compare `06d9114a` against the domain change on `6669731a` on Apple arm64 with OxCaml 5.4.0+ox.
Each pass checks 6 original Cubical Mini files with 375 definitions.
Use one fresh process per file under `/usr/bin/time -lp` with
`check --jobs 1 --diagnostics compact --eval-mode reference` and
the package source root as include directory. Sum the times and retired
instructions and take the maximum RSS per pass.

| Pass | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| before1 | 2.04 | 1.96 | 73334784 | 20133767522 |
| after1 | 2.05 | 1.99 | 73449472 | 20136122795 |
| after2 | 2.05 | 1.98 | 73449472 | 20129484683 |
| before2 | 2.07 | 2.00 | 73302016 | 20133766065 |

Observed 0.005% fewer instructions and 112 KiB higher peak RSS.
Concurrent work affects elapsed time. No speed claim.

Agda 2.8.0 with double checking and all four evaluation modes agree on
the reduced valid domain and reject both a different universe and a
wrong projection. The positive case previously left an unsolved
constraint. Generalization, instance, meta, elaboration, expression
and declaration tests passed. This fixes the isolated domain, while
the original file also needs earlier notation constraints resolved.
