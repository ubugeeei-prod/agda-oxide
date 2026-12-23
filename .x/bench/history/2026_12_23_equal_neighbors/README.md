# Values that repeat a neighbor

Release builds of `9d51ec1d3` before and after the
[change](../../../decisions/3799_equal_neighbors.md), on a 32-vCPU testbox.

## Scaling

One module defines `T{i} = P T{i-1} T{i-1}` and `x{i} = x{i-1} , x{i-1}`, then
checks `refl` at the last level. Written out, that value has 2^n leaves.

| Levels | Before | After |
| ---: | ---: | ---: |
| 20 | 1.17 s, 666 MB | 0.00 s, 24 MB |
| 22 | 4.29 s, 2,597 MB | 0.00 s, 24 MB |
| 40 | budget exhausted, 4,091 MB | 0.00 s, 24 MB |

The least step budget of a comparison under a path between two such trees,
`Endpoint.agda` in `metas_refinement_test.ml`, is unchanged up to 10 levels
and falls from 65,768 to 22,764 at 12.

A value that repeats a part which is not a neighbor, as in
`x{i} = x{i-1} , x{i-2}`, still grows with its written size.

## Corpus

Callgrind instruction counts of 26 files drawn at random from those that finish
within three seconds: 204,278 M → 203,626 M (−0.32%), a geometric mean of
−0.27%. The files range from −2.83% to +2.18%. The file at +2.18%,
`strict-symmetrization-binary-relations.lagda.md` in agda-unimath, spends
256 M more instructions in the garbage collector and 14 M fewer elsewhere.

Two paired runs of 211 files each, on the change before it was rebased, gave
no difference in output on any file that finished under both builds.
