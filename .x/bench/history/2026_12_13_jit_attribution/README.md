# Separating unification work from evaluator code generation

The [partial application change](../2026_12_13_partial_spine_replay/README.md)
reduces work in both cached and native mode. In these builds the only
additional path in native mode is promotion of a Boolean family selector,
including verification of its result. See the
[measurement decision](../../../decisions/1014_jit_attribution.md).

## Completed checks

Compare 8d77bf26 and 36853584 using OxCaml 5.4.0+ox, release builds,
macOS arm64, the pinned fixtures and one worker. Each fresh CLI process
checks one root and all imports. Discard the first round. Rotate the
four configurations through all positions twice and alternate root order.
All [64 measured checks](pairs.csv) matched the exact expected summary
and exited successfully. Steps and family hits agree between modes for
every build and root. The CLI meter counts verified native proposals.

| Root and build | Steps | Family hits | Native hits in native mode | Cached wall ms | Native wall ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Slice.Base before | 3,285,530 | 28 | 17 | 449.97 | 448.81 |
| Slice.Base after | 2,154,683 | 28 | 17 | 376.29 | 376.52 |
| Rational.Solver before | 17,314,919 | 19,711 | 19,704 | 2,098.68 | 2,087.88 |
| Rational.Solver after | 17,062,057 | 19,707 | 19,700 | 2,083.31 | 2,075.94 |

Times above are separate medians. Changes below use medians of ratios
within each round. This can change the sign of a small difference.

| Root | Before → after cached | Before → after native | Cached → native after | Range of last comparison |
| --- | ---: | ---: | ---: | ---: |
| Slice.Base | −15.99% | −16.39% | −0.43% | −1.43% to +2.04% |
| Rational.Solver | −0.78% | −0.41% | −0.37% | −2.92% to +0.29% |

Slice.Base improved in every pair even with code generation disabled.
Its cached allocation fell from 1,680,891,872 to 1,253,431,744 bytes.
Native mode added 48 OCaml heap bytes to each cached sample. This
excludes executable mappings. The selector comparisons cross zero on
both roots. These process timings include setup and offer no reliable
estimate of a separate JIT speedup or warm call cost.

## Woset at the first large assignment

Use the original [Woset input](../2026_12_13_woset_assignment/README.md)
at f92da774dd687f717fd0db4e095768e1b73c7a8f and the checker at 36853584.
In both modes the [six runs](woset.csv) reached the full-context
renaming of meta 69116 at origin 11776 (Simulation.agda, line 694)
after 4,908,858 steps. All exited with resource status 3 inside that
same operation. In native mode there were 280 family selections, two
compile attempts and 266 native calls before entry. Inside the measured
renaming all three counts were zero at each cut. These counters cover
all attempts and calls, including any failed proposal.

Count lambda and Pi bodies instantiated directly by the renamer.
Charge the fuel spent inside each outermost opening, including the
unfinished one. These intervals account for all charged steps in this
sample. Allocation and visits can also incur work without spending fuel.

| Limit | Steps inside | Openings | Steps after eight observations | Share |
| ---: | ---: | ---: | ---: | ---: |
| 8M | 3,091,142 | 342,293 | 1,413,652 | 45.73% |
| 20M | 15,091,142 | 1,674,471 | 8,282,383 | 54.88% |
| 40M | 35,091,142 | 3,896,298 | 19,724,678 | 56.21% |

An 8,192-slot weak table records the latest closure at each body hash.
Count a repeat only on physical body identity. A collision or collection
restarts that slot's count. The eighth observation models the current
selector threshold. No code is generated for these bodies. At 40M,
1,769,211 repeats had different environment list identities. Their
contents could still agree. Sampling depends on object lifetimes.

The [body shapes](openings.csv) follow at most 32 applications to
identify the syntactic head. Counts below use the 40M cut. Both modes
produced identical rows. The last two columns count steps on visits
after the indicated number of observations in the same slot.

| Application head | Openings | Steps | After 8 | After 128 |
| --- | ---: | ---: | ---: | ---: |
| Variable | 45,965 | 16,789,619 | 6,430,103 | 84,799 |
| Definition | 2,308,739 | 14,199,474 | 13,055,376 | 7,920,860 |
| Meta | 1,994 | 3,656,908 | 49,617 | 0 |

Variable-headed applications account for 1.18% of openings and 47.85%
of steps. Trace the need for these results first. Definition-headed
applications sustain more repeated work. Even here only 128 openings
after eight observations cost at least 128 steps each. Those openings
account for 5,062,361 steps. The CSV labels this cost threshold
`costly`. It is separate from the visit threshold. Nested work can
dominate an opening. Neither threshold predicts removable work, elapsed
time or eligibility for compilation.

## Replay

Use disposable checkouts. Set METER to the absolute path of
[measurement.patch](../2026_12_13_evaluator_demand/measurement.patch),
PROBE to [observe.patch](observe.patch) and D to an empty output directory.
In each checkout apply the CLI meter and build the release executable.
Copy the parent executable to `$D/before_meter.exe` and the changed one
to `$D/after_meter.exe`.

```sh
git apply --include='agda-oxide/bin/*' "$METER"
dune build --profile release agda-oxide/bin/agx.exe
```

At 36853584 with the meter still applied, run the driver from the
repository root. The two saved executables never contain the opening
observer. Build that observer separately and use the upstream Cubical
checkout as UPSTREAM. Repeat the last command for cached and native
mode at each of the three limits.

```sh
git apply "$PROBE"
cp .tools/compare.ml "$D/compare.ml"
ocaml -I +unix unix.cma "$D/compare.ml"
dune build --profile release agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
_build/default/agda-oxide/bin/agx.exe check --jobs 1 --eval-mode native --max-steps 40000000 --include "$UPSTREAM" "$FILE"
```

Prefix the `sample` payload with mode, limit and exit status. Prefix
the `shape` payloads with mode and limit. An input or revision change
can change the meta and origin. Confirm entry before interpreting zeros.
