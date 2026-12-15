# Skip readback when no call can appear

[Termination checker](../../../../agda-oxide/semantics/elab/datatypes/termination.ml) · [Previous step](../2026_12_14_termination_members/README.md)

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

## Eta expansion of the remaining type

The next samples put the remaining time in `Termination.expand`.
Before looking for calls, it quoted the clause's remaining type and
evaluated it again, only to count the function binders Agda's
`etaExpandClause` would add. Quotation keeps the weak head, so force the
type first and quote only a function type. A path or datatype result
adds nothing either way.

| Build | Instructions on lines 1–160 | User s |
| --- | ---: | ---: |
| skip readback | 251,051,105,851 | 28.63 |
| also skip non-function quotation | 221,466,823,881 | 25.06 |

Instructions fell another 11.8%. These two changes save checker time
but not evaluator steps: the whole file still exhausts budgets of
150,000,000, 250,000,000, 400,000,000 and 600,000,000 steps. The steps
are spent while elaborating `uaCompGroupEquiv`, whose single
declaration consumed 116,726,023 steps before either change.

## Corpus differential

A binary built from `main` before these two changes and one built after
them checked every one of the 1,257 Cubical f92da774 modules, ten at a
time on the shared machine, comparing the first line of output. 1,240
matched at once. In the other 17 the earlier binary printed nothing,
having been stopped under memory pressure, while the later one reported
the exhausted budget. Rerun alone, four at a time, the earlier binary
reported the same exhausted budget for all 17, so every module gives the
same result with both builds.
