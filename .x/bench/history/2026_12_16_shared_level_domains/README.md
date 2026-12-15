# Shared level domains in TypeTopology

[Decision 2109](../../../decisions/2109_shared_level_domains.md) covers
the domain inference change. Use [the TypeTopology pin](../../../decisions/1930_type_topology_substitution.md)
with `root` set to its source directory. OxCaml 5.4.0+ox on macOS
produced the base executable at 1b7dd4a1 and the candidate at d31be201
with SHA-256 prefixes `9962321a2c46` and `86776210ad27`.

## Original sources

Run each original file under `Dominance/` with
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include "$root"`
and its absolute path. The reference baseline fails all three at
`Lifting.lagda:47:15` with `LevelUniv !=< Set`. Agda 2.8.0 checks
the three files. The changed executable agrees in reference, cached,
native and projection modes with 41 definitions for Lifting, 25 for
Initial and zero for index. The index successfully checks its imports.

## Equal-output control

Copy `Dominance/Lifting.lagda` to `DomainControl.lagda` outside the
fixture. Rename the top-level module to `DomainControl`, add
`--level-universe` to its source options and replace each ` : _}`
by ` : Universe}`. Add the control directory as a second include path.
All twelve reference runs under `/usr/bin/time -lp` report the same
41 definitions with byte-identical output.

Three ABBA blocks of [samples](samples.tsv) show median wall time
of 0.695 s before and 0.700 s after, with 0.675 s of median user time
in both builds. Median maximum RSS rose from 96,788,480 to 96,870,400
bytes and median retired instructions from 6,233,495,990 to
6,234,114,022.5. These measurements under concurrent load establish
no speedup.
