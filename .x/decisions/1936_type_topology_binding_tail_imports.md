# Count the checked importers of the binding-tail fixes

The [binding-tail change](1935_fixed_binding_tails.md) also lets three
unchanged TypeTopology modules check through their imports.

| Original file | Checked definitions | Previous failing import |
| --- | ---: | --- |
| `SyntheticHomotopyTheory/Circle/FundamentalGroup.lagda` | 36 | `Integers-SymmetricInduction.lagda` |
| `UF/Pushouts.lagda` | 89 | `CoconesofSpans.lagda` |
| `UF/SequentialColimits.lagda` | 190 | `CoconesofSpans.lagda` |

The [pinned replay](1930_type_topology_substitution.md) used the original
fixture and default limits. All four Ag2O evaluators produced identical
output for each root. The Ag2O binary from
`91850a5ab9ab3386d9cb363e94edd205da3aa93f` had SHA-256
`f4a8025448fb362d58af70a5439d28a5db94f82081512631b4265b0d4e65e333`.
The reference baseline from `28434c186` stopped at the alternate-reading
limit in each listed import. Pinned Agda 2.8.0 checked every root afresh
with the manifest flags and `--no-libraries --double-check` in a clean
export of pin `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`, reusing checked
dependency interfaces.

The [verified additions](../bench/history/2026_12_15_type_topology_binding_tail_imports/additions.txt)
and [replay records](../bench/history/2026_12_15_type_topology_binding_tail_imports/replay.tsv)
cover these three files. The nearby `Circle/Induction.lagda` reached the
external memory guard on its probe. The `Circle/Construction.lagda` and
`Circle/index.lagda` probes reached the 11-second external wall guard.
