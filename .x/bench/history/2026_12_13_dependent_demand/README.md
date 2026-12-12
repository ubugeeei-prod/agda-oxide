# Where a dependent projection starts costing work

Use these controls to select the [next observations](../../../decisions/0989_dependent_demand.md).
The numbers are differences between independent, fresh checks, including
parsing and finalization. They measure the additional work of checking a
binding. They do not identify the internal calls responsible for that work.

## Hold the context fixed

Both versions of the [Woset probe](operands.csv) have parameters
`p : A ≡ B` and `e : WosetEquiv A B`. They return A. In a local binding
define `weq = e` or `weq = invEq (WosetPath A B) p`. Compare each
row with the corresponding version containing only the weq binding.
These are distinct inputs of the same type. Neither version assumes
that the two equivalences are equal.

| Added binding | Rigid steps | Path steps | Rigid allocated bytes | Path allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| fst weq | 30 | 30 | 44,504 | 40,120 |
| snd weq | 31 | 3,178,865 | 44,816 | 1,417,317,992 |
| IsWosetEquiv.pres≺ (snd weq) | 71 | 3,179,301 | 99,504 | 1,417,507,792 |
| IsWosetEquiv.pres≺⁻ (snd weq) | 85 | 6,358,128 | 109,688 | 2,834,785,056 |
| Both directions as separate bindings | 156 | 9,537,429 | 204,832 | 4,252,293,104 |

The forward direction is a record field. The backward direction is a
function defined using the field, inverse maps and substitution in
Cubical.Relation.Binary.Order.Woset.Base. With the path producer,
the forward use adds 436 steps over the bare second projection. The
backward use costs nearly twice as much as that projection. The step
cost of both directions equals their sum. The [original context](selectors.csv)
without the extra e parameter shows the same pattern. It remains to
be measured whether they repeat one computation.

## Compare with the earlier probes

[Before](pre_sharing.csv) and [after](post_sharing.csv) use the
[sharing study](../2026_12_13_cubical_sharing/README.md#combined-results)
binaries on the same afed6a55 base. The latter includes the four
optimizations through f647b804. Both rounds gave identical step and
allocation differences for each row.

| Added input | Steps before → after | Allocated bytes before → after |
| --- | ---: | ---: |
| First snd weq binding without e | 12,679,901 → 3,178,864 | 1,442,031,640 → 1,417,319,336 |
| Second snd weq binding without e | 12,679,901 → 3,178,864 | 1,442,027,200 → 1,417,314,896 |
| AbGroup.Base lines 217–220 | 47,371,865 → 7,134,504 | 28,467,804,592 → 9,036,150,488 |
| Cubes lines 230–235 | 427,025 → 290,234 | 278,404,504 → 212,045,632 |

Steps for the first snd binding fell by 74.93%, allocation by 1.71%.
Allocated bytes are cumulative. They include intermediate allocations
and cannot establish the size of any single term or the retained heap.
In AbGroup.Base, both runs through 220 completed with 172 definitions.
[Through line 223](selectors.csv), adding InducedAbGroupPath already
exhausted 100 million steps in both runs of the optimized checker.
Do not subtract a successful prefix from a failed check to estimate the
cost of the entire declaration.

## Replay

Use the release meter, one native worker and separate upstream checkout
f92da774dd687f717fd0db4e095768e1b73c7a8f from the sharing study. Cubes
and Subtypes use pinned v0.9. D holds the before and larger binaries.
In a disposable checkout with a fresh directory per invocation, apply
the original driver and then its two variants.

```sh
git apply .x/bench/history/2026_12_13_cubical_expansion/drivers.patch
git apply .x/bench/history/2026_12_13_dependent_demand/controls.patch
ocaml -I +unix unix.cma .tools/expansion_prefixes.ml "$D/before.exe" "$UPSTREAM" "$D/pre_sharing_probe" 2
ocaml -I +unix unix.cma .tools/expansion_prefixes.ml "$D/larger.exe" "$UPSTREAM" "$D/post_sharing_probe" 2
ocaml -I +unix unix.cma .tools/selectors.ml "$D/larger.exe" "$UPSTREAM" "$D/selectors_probe" 2
ocaml -I +unix unix.cma .tools/operands.ml "$D/larger.exe" "$UPSTREAM" "$D/operands_probe" 2
```

Each driver reversed input order on the second round. Builds ran
concurrently with part of this study. Use the counts for localization.
The CPU samples do not constitute a paired timing comparison.
