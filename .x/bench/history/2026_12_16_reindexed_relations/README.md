# Pull back a relation in a nested record

[Decision 2122](../../../decisions/2122_reindexed_relations.md) explains
the refinement. Set `root` to the source directory of the
[TypeTopology pin](../../../decisions/1930_type_topology_substitution.md).
On macOS with OxCaml 5.4.0+ox the base at 45d3877d has executable
SHA-256 prefix `b08711b0d9d6`. The candidate at e2c0ebb5 after 8ea20f83
has prefix `7a61bcbc0617`.

## Original files

Append the absolute path to each file below to
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include "$root"`.
The reference base gets stuck on `refl` in `UF/SIP-Examples.lagda` at
1616:6. Agda 2.8.0 accepts the four files. All four Ag2O evaluators
check them at default limits. These are single reference runs.

| Path | Definitions | Wall s | User s | Maximum RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| OrderedTypes/Frame.lagda | 109 | 5.13 | 4.62 | 536510464 |
| OrderedTypes/sigma-frame.lagda | 71 | 6.01 | 5.33 | 512245760 |
| TWA/SIP-IntervalObject.lagda | 157 | 4.80 | 4.64 | 617644032 |
| UF/SIP-Examples.lagda | 545 | 6.68 | 5.22 | 530350080 |

Agda also checks `Categories/Examples/Magma.lagda`. The candidate
still fails to match on `magma-hom` at 61:18 in reference mode.

## Equal-output comparison

Run the same command in reference mode on
`deprecated/StructureIdentityPrinciple.lagda`, which exercises projected
indices. Both executables print byte-identical output for 178 definitions.
Three ABBA blocks of [`/usr/bin/time -lp` samples](samples.tsv) have
median wall time 0.60 s on both builds. Median user time increased from
0.575 to 0.580 s. Median maximum RSS changed from 84,271,104 to
84,262,912 bytes and median retired instructions from 5.203 to 5.201
billion. These samples establish no speedup.

Native checks passed 82 index, 12 context, 47 clause, 39 generalization,
106 meta and nine session cases, plus the coverage, generalization and
level differentials. `dune build @lint` passed.
