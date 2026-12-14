# Skip readback when no call can appear

[Termination checker](../../../../agda-oxide/semantics/elab/termination.ml) · [Previous step](../2026_12_14_termination_members/README.md)

`Cubical.Algebra.Group.GroupPath` at
[f92da774](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Algebra/Group/GroupPath.agda#L153)
exhausts the default budget and blocks 280 of the 447 Cubical files
that do not check. Sampling `uaCompGroupEquiv` showed 53% of samples
in `Termination.expand_meta`, which evaluated each solved
metavariable and walked its readback with `readback_may_call`. That
read forced transports and Glue across the univalence proof of
`GroupPath`, although `uaCompGroupEquiv` never calls itself.

Before evaluating, walk the environment and the term without forcing.
A definition completed before the group's first id only mentions
earlier ids, and evaluation rules only add such definitions and the
arguments they receive. If the walk meets no definition at or after
the first member and no unsolved metavariable, readback cannot expose
a call. Every other case keeps the original evaluation and readback.
The walk reads each solved metavariable once and gives up after 65,536
nodes, answering that a call is possible.

Release OxCaml 5.4.0+ox binaries on arm64 macOS under shared load,
checking lines 1–160 of `GroupPath` with its imports and
`--max-steps 1000000000`. Both printed
`checked Cubical/Algebra/Group/GroupPath.agda (114 definitions)`.

| Build | Instructions | User s |
| --- | ---: | ---: |
| before | 343,484,165,728 | 34.47 |
| after | 253,316,451,299 | 23.24 |

Instructions fell 26.3%. The whole file still exhausts the default
budget of 100,000,000 steps with either build, and still exhausts it
at 400,000,000. It checks at 1,000,000,000.

Termination tests now reject a call hidden in a later `where` helper
and in a solved implicit argument, and accept the decreasing variant.
Agda 2.8.0 agreed on all three. The termination, elaboration and
upstream fixture suites pass.
