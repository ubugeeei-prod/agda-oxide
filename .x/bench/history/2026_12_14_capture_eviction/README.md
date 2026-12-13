# Captured graph eviction in GroupPath

For [decision 1189](../../../decisions/1189_capture_eviction.md),
compare 3681dc1c with two replacement policies in the existing structural
capture table. The baseline keeps the first 16 pairs in each bucket.
`keep_15` prepends the new pair to a full bucket after copying its first
15 list cells. `restart` begins the full bucket again with the new pair.
All three use the pinned OxCaml compiler on Apple Silicon.

Use Cubical f92da774 `Cubical/Algebra/Group/GroupPath.agda`.
The input `group_unit.agda` takes lines 1–56 and 140–149, omitting two
independent induced-group constructions. The input `group_id.agda` takes
the first 149 lines intact. In both files name the module after the
file and use the library and module options
`--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness --lossy-unification`.
Agda 2.8.0 accepted both files.

Measure fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT group_unit.agda`.
The [three comparisons](unit.csv) used the default budget, byte-identical
stdout for 60 definitions and no diagnostics. The table reports medians.
Several concurrent builds and checks shared the host. Compare instructions
as well as elapsed time.

| Median | Baseline | Keep 15 | Restart |
| --- | ---: | ---: | ---: |
| Wall seconds | 7.92 | 4.82 | 4.55 |
| User seconds | 5.78 | 3.30 | 3.37 |
| Peak RSS bytes | 213,827,584 | 220,790,784 | 221,446,144 |
| Instructions | 48,911,213,660 | 24,897,532,709 | 24,869,747,168 |

Keep 15 retired 49.10% fewer instructions and used 3.26% more peak RSS
than the baseline. Restart reduced instructions by a further 0.11% and
had lower median wall time, but higher median user time and peak RSS
than Keep 15.

The [longer prefix](pairs.csv) used the same command with
`--max-steps 250000000` for both builds as a diagnostic measurement.
Both checked 113 definitions with identical output. The order alternated.
This budget applies only to that experiment.

| Median | Baseline | Keep 15 | Reduction |
| --- | ---: | ---: | ---: |
| Wall seconds | 40.52 | 36.49 | 9.95% |
| User seconds | 27.40 | 24.68 | 9.93% |
| Peak RSS bytes | 1,585,446,912 | 1,583,431,680 | 0.13% |
| Instructions | 214,302,501,133 | 190,425,919,224 | 11.14% |

All 215 native unification cases passed with each replacement policy.
The three builds agreed with Agda 2.8.0 on the
[three positive and three negative controls](../2026_12_14_cubical_readback/README.md)
in reference, native, projection and cached modes. The repeated-capture
tree still produced a resource error at 500 steps with Keep 15.

The full upstream source still exhausts the default budget during
`InducedGroupPathFromPres·` on line 138, before reaching `uaGroupId`.
Neither extracted input adds an upstream module to coverage.

| Build | SHA-256 |
| --- | --- |
| Baseline | `5459f85d469eb2a5c24d08769b1ecba4b6c2a886a65dace205c4858131a5eec3` |
| Keep 15 | `7f63778169686a63e705bb496f00651f6756c8bff8d7031814f5226fe673f14d` |
| Restart | `89e02cb2f0ac22525f1a4b8ae631b1afe51182c58f33459fc38c65d8dc7bcd1c` |
