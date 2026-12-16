# Path calls under a vetoed transport prefix

Compare the [previous EvalJIT driver](../2026_12_16_path_steps/README.md)
with [short application reuse](../../../../agda-oxide/jit/eval/path_calls.ml)
and the [updated driver](driver.patch). The default checker does not
activate this mechanism. [Decision](../../../decisions/2279_path_observer.md)
records the conditions for using it.

## Whole processes

Use the medians of three fresh processes without diagnostic counters
on checker `da156990`. The last two rows repeat the long comparison
once after applying the checker changes through `73b17dc5`, including
retained calls under unique inference. `candidate` keeps 64 slots
and `compact` is the selected 32-slot version.

| Simulation budget | Build | Retired instructions | Allocated bytes | Peak RSS in bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | base | 166,279,880,331 | 24,436,142,200 | 495,943,680 |
| 100M | candidate | 166,260,470,666 | 24,336,594,096 | 485,638,144 |
| 100M | compact | 166,036,424,069 | 24,336,826,720 | 493,453,312 |
| 600M | base | 944,301,597,719 | 146,654,076,720 | 1,624,965,120 |
| 600M | candidate | 937,850,275,109 | 144,942,107,264 | 1,751,056,384 |
| 600M | compact | 937,773,445,717 | 144,943,824,064 | 1,775,910,912 |
| 600M | new_base | 959,972,041,770 | 146,654,077,440 | 1,741,357,056 |
| 600M | new_compact | 952,760,041,170 | 144,943,824,784 | 1,818,132,480 |

At 100M, `compact` used 0.1464% fewer instructions, 0.4064% less
allocation and 0.5021% less peak RSS. At 600M the changes were
−0.6913%, −1.1662% and **+9.2892%**. The updated pair changed
by −0.7513%, −1.1662% and **+4.4089%**. The earlier peak of
1,552,351,232 bytes in the instrumented `kc` run would have given
the opposite sign. Keep counting and performance runs separate.

All Simulation processes stopped at the step budget with status 3.
The origin, solved count, meta count and pending count remained
`11570 64596 69010 33` at 100M and `11452 64620 69010 0` at 600M.
Neither budget finished Simulation. Stdout matched within each
root and budget. Three controls finished at 100M with status 0
and zero path openings in both new variants. Cumulative allocation
rose by eight bytes in each. Changes below are relative to `base`.

| Control | 64 slots, instructions | Peak RSS | 32 slots, instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| HITs/SmashProduct/Hexagon | −0.0029% | −0.10% | +0.0242% | +0.80% |
| HITs/Sn/Multiplication | +0.0336% | −1.24% | +0.0414% | −0.53% |
| Data/Nat/Root | +0.0081% | +0.48% | +0.0716% | +0.16% |

## Which openings were excluded

[Trace](parent.patch) the outer prefix mode independently of its
current flag. All 8,198 previously excluded openings occurred inside
a recording that had already been vetoed. Glue was idle. The prefix
stayed vetoed on return, and its mark was already at the depth limit
on entry and exit. None belonged to warmup or to a still valid prefix.
The [broad probe](joined.patch) and the [narrow guard](veto.patch)
had the same hit counts. Keep recording prefixes out of the rule.

| 600M outer state | Openings | Ordinary budget charged | Hits in base | Hits in compact | Ticks replayed in compact |
| --- | ---: | ---: | ---: | ---: | ---: |
| Idle | 44,132 | 42,000,638 | 797,700 | 2,410,616 | 11,781,249 |
| Vetoed | 8,198 | 7,742,117 | 0 | 447,064 | 2,191,821 |

All three [parent traces](parents.csv) saw 5,647,419 prefix hits
for 39,471,738 ticks. Earlier Glue reuse stayed at 1,087,886 hits
for 37,137,840 ticks. Reusing parents bypassed 73,782 additional
field hits, so adding their savings again would double count work.

## How much to observe

| 600M build | Path hits | Ticks replayed | Ordinary observations | Effect vetoes |
| --- | ---: | ---: | ---: | ---: |
| base, three ticks | 797,700 | 9,505,252 | 569,497 | 3,536 |
| open, three ticks | 947,208 | 11,280,178 | 673,922 | 4,048 |
| two, two ticks | 1,732,158 | 12,850,078 | 769,980 | 55,872 |
| one, one tick | 3,017,088 | 14,135,008 | 1,953,028 | 55,872 |
| app and candidate, one tick only for applications | 2,859,704 | 13,977,624 | 914,992 | 55,872 |
| compact, same rule | 2,857,680 | 13,973,070 | 918,028 | 55,872 |

The one-tick application guard avoided 1,038,036 observations
relative to admitting all one-tick bodies. It gave up 157,384 hits.
The 32-slot table lost a further 2,024 hits and allocated 1,716,800
more bytes than the 64-slot version. It halves the maximum number of
retained entries. Neither the size nor the transitive reach of an
individual result is bounded by the slot count.

The [packed trial](packed.patch) wrote unboxed records directly
into the 32 slots. In one 600M process it saved 53,897,152 bytes
relative to the `compact` median but added 1,044,766,475 instructions.
Its coverage was identical. Keep the nullable array.

The [audit](audit.patch) ran the ordinary call with path reuse
disabled for every hit after restoring pre-hit fuel and depth bound.
Compare the result, fuel, depth and exact maximum, enclosing mark,
block bound, demand, solution and meta counts, pending list,
record-line count, both observers and the effect stamp. The
305,373 short and 2,857,680 long replays in `compact` agreed,
including 175,332 one-tick hits under a veto. The updated long
audit also agreed. The audit restored 12,077,663 field and body
hits, including those bypassed by the previous rule. All replayed
ticks remain charged.

## Check the heap peak separately

[GC diagnostics](gc.csv) reran each 600M variant once with
`OCAMLRUNPARAM=v=0x1000` and the same settings as its plain run.
Read the named runtime counters at process exit. Keep these rows
out of the performance medians. All stop fields and outputs matched.

| Build | Promoted words | Major collections | Maximum heap in words |
| --- | ---: | ---: | ---: |
| base | 1,698,262,967 | 57 | 195,294,014 |
| candidate | 1,690,651,662 | 58 | 202,731,408 |
| compact | 1,687,075,205 | 56 | 215,415,760 |
| new_base | 1,700,349,464 | 57 | 211,191,466 |
| new_compact | 1,688,382,443 | 56 | 220,177,381 |

Both 32-slot comparisons show fewer promotions and a higher
heap maximum. On the updated checker, promotions fell by
11,967,021 words while the maximum increased by 8,985,915 words.
These counters cannot distinguish live data reached through the
slots from the effect of collection timing on heap capacity.

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox, one worker and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Prepare `new_candidate`
from the [previous recipe](../2026_12_16_path_steps/README.md#reproduce)
in a disposable `$TREE`. Set `$HERE` to this directory in the checkout.
Run the following from the checkout to get `base`.

```sh
LIB=agda-oxide/jit/eval
git diff cb1f98fd da156990 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use separate copies for each variant. Apply patches inside the tree
with `git apply --no-index -p1`.

* Add [parent.patch](parent.patch) to `base` for `probe`. Add
  [joined.patch](joined.patch) to `probe` for `joined`. Use these
  diagnostics with one worker only.
* Add [veto.patch](veto.patch) to `base` for `open`. For `two` or
  `one` change `let minimum_ticks = 3` in `$LIB/path_calls.ml` to
  the respective threshold in separate copies of `open`.
* Add [application.patch](application.patch) to `open` for `app`.
  Add [trial_audit.patch](trial_audit.patch) to `app` for `audit`.
* For `compact` start from `base` and install the common guard and
  the implementation as follows.

```sh
(cd "$TREE" && git apply --no-index -p1 "$HERE/driver.patch")
for file in path_calls.ml path_calls.mli
do
  git show "0264f540:$LIB/$file" > "$TREE/$LIB/$file"
done
```

* For `candidate` change `let capacity = 32` to `let capacity = 64`
  in `compact`'s `path_calls.ml`. The measured copies of the interface
  before the final audit used `never supplies a result` in place of
  `never installs an entry` in the comment on zero-cost observations.
* Add [audit.patch](audit.patch) to `candidate` for `validation`
  or to `compact` for `check`. Add [census.patch](census.patch) or
  [packed.patch](packed.patch) separately to `compact` for
  `attributed` and `packed` respectively.
* For `new_base`, `new_compact` and `new_check` start from the
  corresponding unprefixed variant and update the checker.

```sh
git diff da156990 73b17dc5 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use the [release build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and each root, limit, `SEG`, `DROP` and `FLOW`
from [runs.csv](runs.csv). Leave blanks unset. For `SEG=census`
set `LEFT=count BOUNDS=count`. Compare exit status, stdout and
the `end` row. Read instructions and peak RSS from `/usr/bin/time -lp`
and allocated bytes from the last `stats` field.

* [events.csv](events.csv) uses zero-based offsets 0–4 of `stats`
  after the mode, `fields` 6, `bodies` 1, `links` 3 and 7, then
  `reuses` 0–5.
* [audit.csv](audit.csv) takes `reuses` 6–11. Each row must sum
  to the same run's hit count.
* [parents.csv](parents.csv) copies `parent` then repeats the
  process totals `prefix` and `gate` on both rows. Parent codes
  0, 1 and 2 mean outside, warmup and recording. Entry and exit
  are three times the Glue state plus the prefix state. Idle,
  watching and vetoed have codes 0, 1 and 2.
