# Protect expensive transport bounds

[Decision](../../../decisions/2160_bound_queues.md) · [Raw runs](runs.csv) ·
[Integration controls](recent.csv)

## Shared table

Compare the ordinary checker with the two queues on `1eb1a35f`. Use
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`, one worker, the
pinned OxCaml 5.4.0+ox release compiler and macOS arm64. Each fresh CLI
process includes imports and setup. Rows for Hexagon and Simulation are
medians of three per arm. Both arms have the same number of steps across
repeats of that arm. Sn has one baseline and three queue runs. Nat has
one pair. Report process allocation and maximum RSS separately.

| Input | Variant | Steps | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| Hexagon | Base | 27,798,773 | 119,075,600,685 | 13,118,578,152 | 1,005,223,936 |
| | Queues | 23,946,757 | 115,357,395,880 | 13,117,688,088 | 1,002,078,208 |
| Simulation | Base | 91,847,157 | 178,524,633,592 | 28,292,164,904 | 465,780,736 |
| | Queues | 91,590,098 | 177,068,613,343 | 28,294,331,152 | 469,860,352 |
| Sn/Multiplication | Base | 21,099,500 | 88,412,258,872 | 12,119,544,744 | 668,123,136 |
| | Queues | 21,116,806 | 88,133,595,835 | 12,118,548,024 | 654,786,560 |
| Nat/Root | Base | 8,146,532 | 18,592,808,136 | 2,960,493,472 | 212,303,872 |
| | Queues | 8,107,869 | 18,466,668,846 | 2,960,493,472 | 211,632,128 |

Hexagon saves 13.86% of steps and 3.12% of instructions. Simulation
saves 0.28% of steps and 0.82% of instructions, with 2,166,248 extra
allocated bytes and 0.88% higher median RSS. Sn spends 17,306 extra
steps (+0.08%). Small differences in single pairs are inconclusive.

Simulation stops deliberately just after installing meta 68,856 at
origin 11,459, with 64,459 solutions, 68,888 metas and 32 pending.
The checkpoint column gives these four state counts, remaining fuel
and the installed meta. The driver exhausts the remaining fuel. Exit
3 never means a successful check. Reserve run `r4sim` exhausted 100M
before reaching this point. Leave its step count blank. The five
completed controls match stdout byte for byte.

Repeated one pair per input after integrating `7851d826`. Hexagon and
Simulation saved the same 3,852,016 and 257,059 steps respectively.
Sn again paid 17,306 more steps. Woset and Displayed/Subst paid
identical steps before and after.

## Screens and rejected alternatives

The [old sweep](../2026_12_14_constant_paths/README.md) showed the
cost of losing cheap publications. Here every variant keeps the same
256 slots and checks all four keys on lookup.

- `reserve` partitions each bucket, with `RESERVE` expensive slots
  and a descendant work floor of `PROTECT`. Zero uses the original
  policy. One reserved slot at four ticks increased Hexagon work
  69.43%. Two at 64 saved 13.07%. At 256 the Simulation prefix
  regressed. `chance` grants one more miss before eviction and
  optionally promotes hits from the back half. It saved less on
  Hexagon. These screens use one process per setting.
- `split` compiled the fixed two plus two partition. It failed the
  existing four-collision test. `flex` allowed borrowing while shifting
  both classes together at the boundary. `queue` preserves the order
  of each class and passes both homogeneous and mixed bucket tests.
- `built` measures seeding a newly closed transport line from the
  maximum bound of its actual captures. `seed` also derives bounds
  when constructing lambdas on the split table. `TALLY=1` counts
  attempts, publications and subsequent hits separately. Nothing
  was published for the 98 closed lines in the Simulation prefix.
- `compose` repeats construction on the selected queues. `SEED=0`
  leaves publication off, 1 carries closed line bounds, 2 derives
  selected path lambdas from available capture bounds, and 3 tries
  all lambdas in eligible scopes. These are standalone probes.
  Their setup differs from the main comparison.

| Construction on queues | Hexagon steps | Hexagon instructions | Simulation steps | Simulation instructions |
| --- | ---: | ---: | ---: | ---: |
| Off | 23,946,757 | 115,540,775,656 | 91,590,098 | 177,262,452,654 |
| Closed lines | 23,929,838 | 115,516,609,845 | 91,590,098 | 177,288,308,596 |
| Selected lambdas | 23,944,987 | 115,885,360,532 | 91,587,500 | 181,018,224,454 |
| All eligible lambdas | 23,943,241 | 118,471,614,822 | 91,897,274 | 230,347,309,157 |

The broad scan spends 29.95% more instructions and 6.57% more allocation
on Simulation. Even the selective variant spends 2.12% more instructions
to save 2,598 steps. Leave construction unchanged. None of the probes
may publish a result from a different solution scope.

## Reproduction

Start with a separate archive of `1eb1a35f` per build. Apply
[meter.patch](meter.patch) with `git apply --no-index -p1` in each
archive outside the repository. Use only that patch for `base`. Add
the patch matching the build column for reserve, chance, split, flex
and built. For seed apply split.patch before seed.patch. For queue copy
`agda-oxide/semantics/core/eval/eval_limits.ml` from the implementation
commit. Compose adds compose.patch on top of queue. For recent and
after start from `7851d826` and repeat base and queue. Replace the
environment and root using the CSV. The command for `q1hex` is

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
CUT=64459 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/HITs/SmashProduct/Hexagon.agda"
```

Subtract `remaining` or the fifth `stop` field from 100,000,000.
The exit hook prints `Gc.allocated_bytes`. Use `time -lp` for retired
instructions and peak resident bytes. Counter builds include instrumentation.
The patches are for disposable measurements only.
