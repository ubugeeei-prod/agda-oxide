# Group members in termination mentions

[Termination checker](../../../../agda-oxide/semantics/elab/datatypes/termination.ml) · [Baseline](../2026_12_14_sub_second_baseline/README.md)

The strongly connected components of a definition group come from the
definitions each clause mentions after solved metavariables are
instantiated. In `Cubical.Algebra.AbGroup.Base` at
[f92da774](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Algebra/AbGroup/Base.agda#L260),
a 157-node clause instantiated to a term that took 9,537,904 node
visits. The list of mentioned definitions reached 2,515,323 entries,
almost all duplicates of non-members. Across the module, 497,892 raw
nodes became 38,559,156 visits. Only group members affect the
components, and the list was filtered to them afterwards.

Collect only group members, once each. The set of members found and
the components are unchanged. An identity table over visited nodes was
also tried. The instantiated terms are mostly unshared, so structurally
equal nodes filled the same buckets and the check retired 717.8 G
instructions instead of 53.1 G. It was not kept.

Release OxCaml 5.4.0+ox binaries on arm64 macOS under shared load,
alternating two runs each of
`ag2o check --jobs 1 --diagnostics compact --include "$ROOT" Cubical/Algebra/AbGroup/Base.agda`.
Both printed `checked Cubical/Algebra/AbGroup/Base.agda (260 definitions)`.

| Build | Instructions | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| before | 53,098,954,693 · 53,086,795,399 | 6.24 · 6.16 | 435,602,104 · 435,503,800 |
| after | 49,682,544,334 · 49,644,864,337 | 5.94 · 5.84 | 416,105,144 · 414,302,904 |

Instructions fell 6.46% and peak RSS 4.4%. Instantiation itself still
builds the large term. Agda's `RecCheck` reads `instantiateFull`
without normalizing. Reading meta solutions as values without quoting
them would remove that cost and needs a separate decision.

The termination, elaboration and fixture suites pass.
