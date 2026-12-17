# Repeated path equations in Cubical Woset Simulation

[Decision 2460](../../../decisions/2460_path_retries.md) describes
the reuse rule. Both builds check all 288 definitions of the same
[Cubical module](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda).
Root steps exclude imports. Plain native process counters include
imports and shutdown. Each execution starts in a fresh process.

| Metric | Forwarding metas | Path retries | Change |
| --- | ---: | ---: | ---: |
| Root steps | 488,885,099 | 298,700,533 | −38.90% |
| Instructions retired | 1,051,009,948,010 | 641,741,092,739 | −38.94% |
| Peak RSS in bytes | 938,033,152 | 845,496,320 | −9.86% |
| Steps at line 676 | 219,157,263 | 125,308,506 | −93,848,757 |
| Steps at line 684 | 224,419,907 | 128,049,048 | −96,370,859 |

The two line totals decrease by the entire gross saving. Graph
probes and hit charges run at the retry caller's origin. The 284
assignment samples have identical non-cost fields. The final
assignment count is 65,573 with 69,968 metas and 4,333 retractions.
All four plain modes report the same success. Native accepts
298,700,533 steps and reports resource exhaustion at 298,700,532.
The [deliberately invalid final proof](../2026_12_18_forwarding_metas/README.md#completed-check)
still fails at 934:27 in the plain native process.

## From sampled stacks to actual equations

The [previous profile](../2026_12_18_forwarding_metas/README.md#remaining-root-work)
found many samples at assignment count 64,654. At the two hot
origins, 116 individual retries cost at least 10,000 steps. Of
these, [52](retries.csv) enter and leave at that count. All 52
preserve the meta count, the retraction count and the pending list.
Lines 676 and 684 contribute 26 each, costing 198,642,793 and
203,658,690 steps respectively.

The ten expensive equations at cursor positions 11–20 have the same ordered operand digests as entries 0–9.
The same pattern holds for entries 27–36 and 38–47. All twenty
later equations have argument depth one higher. Neither operand
has the earlier identity. The first observed graph mismatch in
each pair is a separately built literal. Comparing integer values
of small naturals lets both raw graphs match without solving,
opening a closure, or using a digest as evidence.

## Cost of the guards

The [search log](probes.csv) records 66 graph comparisons against
stored paths. The 20 successful comparisons spend 31,348 steps
and the 46 misses spend 3,682. One entire search costs at most
2,783 steps here, below the 8,192 limit. The two sets of ten
later retries originally cost 93,848,757 and 96,370,859 steps.
Subtract 35,030 graph steps and 20 hit ticks from 190,219,616 to
obtain the measured saving of **190,184,566 root steps**.

Only a path that completed with no semantic use of argument depth
qualifies. The session rechecks the current path shape and solved
blocker. Neither a sampled assignment count nor the absence of
a committed assignment suffices to skip a retry.

## Representation and controls

The [controls](controls.csv) use the same five inputs and the same
checked baseline as the [forwarding experiment](../2026_12_18_forwarding_metas/README.md#completed-controls).
All 60 processes exit zero with identical output per root.
Compare independent medians of three samples to checked.
The first three change columns are retired instructions.

| Root | Flags | Pass | Kind | Kind RSS |
| --- | ---: | ---: | ---: | ---: |
| hex | -0.008% | -0.023% | +0.009% | -0.007% |
| sn | +0.423% | +0.453% | -0.023% | +0.866% |
| nat | +0.480% | +0.469% | +0.036% | +0.008% |
| join | -0.128% | -0.122% | +0.001% | +0.066% |
| poly | -0.074% | -0.022% | ≈0% | +0.080% |

The flags build captures two booleans in the graph walk. It raised the
median Nat peak from 206,307,328 to 220,823,552 bytes. The pass build also
threads the candidates through the pass and returns early for an
empty queue. Its Nat peak is 220,512,256. The selected version
(kind) uses one tag for spine, capture or retry matching. Its Nat
peak is 206,323,712. The controls have the same root step counts
and no new path probes. These experiments do not isolate GC layout
effects. The sum of the five instruction medians moves from
381,675,740,307 to 381,676,896,769 (+0.0003%).

Plain Woset uses 642,197,089,668 instructions and 862,715,904
peak bytes with flags, and 642,219,786,284 instructions and
859,340,800 peak bytes with pass. Both report 288 definitions.

## Reproduction

Start with the [forwarding setup](../2026_12_18_forwarding_metas/README.md#reproduction),
including the Cubical revision, toolchain, plain command and negative
control. Checked is `e0e09020e3b5ed325c6d145e54ac7cfe40096b77`.
Kind is `95ac6836e22d42808c5af332113518553d1d8702`. Use the native evaluator, one job and
1,400,000,000 steps for the process counts. Run each of the five
completed controls three times at 100,000,000 steps.

* For flags apply [the two flags](flags.patch) to kind. For pass
  apply [the loop change](pass.patch) on top of flags. Leave all
  tracing off for instructions and RSS.
* For diagnostics on checked and kind apply the five tracing
  patches through wide logging as described in the preceding setup,
  followed by [origin counts](../2026_12_18_forwarding_metas/origins.patch).
  Set `SOLVE23=65586 READ28=32768` for Woset. Use `SOLVE23=0` for the
  controls. Compare `finish38` and the first eight fields of each
  `point23`. The controls preserve all five root step counts. The
  allocation counters on kind exceed those on checked by eight
  bytes per control.
* On a separate traced checked tree add [the retry log](retry.patch).
  The optional [stack sampler](../2026_12_18_forwarding_metas/frames.patch)
  was enabled for this run. Keep `retry38` rows at 64,654 before
  and after the comparison for the retry CSV. The cutoff is 10,000
  steps at either token. Hashes and cursor positions are diagnostic.
* On traced kind apply [the probe log](probe.patch). The CSV keeps
  all `probe39` rows. Sum the individual steps column, counting a
  single extra tick for each successful search. The last column is
  cumulative within a search. The `path39` rows include slow
  candidates that fail eligibility.
