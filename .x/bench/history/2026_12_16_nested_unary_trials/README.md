# Nested unary constructor trials

[Decision 2111](../../../decisions/2111_nested_unary_trials.md) covers
the inference change. Use [the TypeTopology pin](../../../decisions/1930_type_topology_substitution.md)
with `root` set to its source directory. On macOS with OxCaml 5.4.0+ox
the base at 87763129 has executable SHA-256 prefix `bdb18f5b6fd2` and
the candidate at d8e6c61c has prefix `ec38f153ec0a`.

## Original sources

Check each input with `check --jobs 1 --diagnostics compact --eval-mode "$mode" --include "$root"`
and the absolute source path. The reference base fails both files at
`UF/TruncationLevels.lagda:50:22` with two Decimal candidates. Agda
2.8.0 checks both originals. All four modes (reference, cached, native,
projection) with default limits check 32 definitions for
`UF/TruncationLevels.lagda` and 31 for `UF/TruncatedTypes.lagda`.
The initial candidate still exhausted the resource budget on
`UF/Truncations.lagda` and `UF/ConnectedTypes.lagda`.

## Equal-output control

Copy the first file to `TruncationControl.lagda` outside the fixture.
Rename the top-level module to `TruncationControl`, add
`--level-universe` to the source options and qualify only the outer
`succ` on line 50 as `ℕ₋₂.succ`. Include the control directory as a
second search root. Both executables check 32 definitions and all
twelve reference outputs are identical.

Three ABBA blocks of [/usr/bin/time -lp samples](samples.tsv) give
median wall time of 0.135 s before and 0.125 s after, with user time
of 0.120 and 0.115 s. Median maximum RSS increased from 34,275,328
to 34,447,360 bytes. Median retired instructions went from
1,008,633,760.5 to 1,007,823,619.5. The short timings under concurrent
load establish no speedup.
