# Shorten the lifetime of transport keys

On the 100M-step Woset Simulation prefix, one short ring for pairs
with a variable body cut the operand reference bound from **128 to
80**. The median lifetime of evicted variable entries fell from
**2,302 to 677 ticks**. Lookup visited **27.37% fewer slots** while
retaining 99.92% of the previous skipped work.

This does not explain the [earlier peak RSS increase](../2026_12_15_eval_jit_warmup/README.md).
Clearing all entries in the active table freed a median of just
6.82 KiB before the change and 5.13 KiB afterwards. Whole-process
peak RSS increased 0.37% in this comparison.

## Reachable and reclaimable memory

The [survey](survey.patch) counted words reachable from the current
inspection's ring arrays with `Obj.reachable_words`. This includes the
ring storage, versions and all reachable blocks, including static
blocks. Each shared block is counted once within a measurement. It
excludes the owner's other fields. Sample before visit 256 and every
4,096 visits afterwards in each inspection. Both runs gave 418 samples.

| Reachable words, eight bytes each | Before median | After median | Before max | After max |
| --- | ---: | ---: | ---: | ---: |
| Rings and all keys | 38,006 | 37,410 | 38,814 | 38,360 |
| Above the four incoming operands | 37,560 | 37,005 | 38,485 | 38,031 |
| Keys alone | 37,665 | 37,194 | 38,473 | 38,144 |
| Level operands | 36,508 | 36,334 | 36,904 | 36,748 |
| Family operands | 37,063 | 36,670 | 37,810 | 37,631 |

For the second row, subtract the incoming graph and the wrapper pair
from the joint graph. For the third row, subtract the outer array,
ring records, slot arrays and nine words per occupied version. The
last two rows overlap substantially. Adding them would double-count
shared closures.

For a different question, the [clearing probe](drop.patch) ran two
full major collections at visit 4,096 and every 65,536 global visits
thereafter. It then cleared just the current rings, reset their cursors
and collected again. The first two live word counts agreed at all
[25 points per run](drop.csv). The third collection measured the
decrease in live words while the ordinary evaluator, current operands
and table containers stayed live.

| Live words released | Min | Median | Max |
| --- | ---: | ---: | ---: |
| Four rings of eight | 366 | 873 | 1,128 |
| Two rings of eight and one of four | 276 | 657 | 846 |

The decrease was smaller at 22 points and identical at three. The
median fell 24.74%. This is a sampled live heap difference. Earlier
clears change later residency and forced collections affect GC timing.
The diagnostic runs still stopped at the same counters but reused
1,034,535 and 1,032,428 prefixes respectively. Exclude them from
instruction, allocation and peak RSS comparisons. These observations
cannot identify the cause of a process-wide memory peak.

## Which entries to keep

The original table split both classes by binder level parity. When
either family had a variable body, 450,273 of 450,616 hits came from
the four newest installations in their ring. All these hits cost
three ticks. For the other pairs, 88,192 of 583,994 hits required the
older half of the ring. Keep both full rings for those pairs. Pool
variable pairs across levels in one four-entry ring and retain the
exact binder level guard.

The [residency samples](lifetime.csv) count the interval between two
successful installations in the same owner, ring and slot. They omit
entries still resident when the owner exits. A tick interval is the
difference in remaining fuel. Report sorted element `floor(p * n)`
with a zero-based index for a quantile below one.

| Evicted entries | Median visits | Max visits | Median ticks | 95th percentile ticks | Max ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Variable, before | 90 | 8,371 | 2,302 | 63,254 | 389,407 |
| Variable, after | 24 | 1,601 | 677 | 22,046 | 74,319 |
| Other, both | 24 | 539 | 689 | 9,299 | 75,273 |

Search the populated slots newest first. An empty slot ends the walk
until the first wrap. A full turn always ends it. No hit changes the
cursor. The [slot counters](visits.patch) include misses and empty
slots. A visit to an occupied slot can fail on the level alone.

| Woset work | Previous | Final |
| --- | ---: | ---: |
| Prefix attempts | 1,637,634 | 1,637,634 |
| Slot visits | 9,447,233 | 6,861,723 |
| Occupied slots visited | 9,435,188 | 6,860,263 |
| Installations | 600,816 | 602,932 |
| Hits | 1,034,610 | 1,032,494 |
| Ticks replaced by charges | 8,235,451 | 8,229,103 |

## Whole-process cost

[Comparison 1](totals.csv) alternated before, final, final, before,
before, final with the same 100M-step limit. Each column is a median
of three complete processes, including startup and all guard costs.

| Woset Simulation | Previous | Final | Change |
| --- | ---: | ---: | ---: |
| Retired instructions | 191,876,701,166 | 191,788,957,419 | −0.046% |
| Allocated bytes | 28,895,473,160 | 28,897,155,760 | +0.006% |
| Peak resident bytes | 1,116,536,832 | 1,120,649,216 | +0.368% |

The shorter window trades 2,116 extra ordinary comparisons and
installations for lower retention. Peak RSS ranges overlapped.
Woset exhausted its budget at origin 11459 with 64,495 solutions,
68,925 metas and 32 pending constraints. A separate recomputation
checked all 1,032,494 prefix hits and 164,791 Glue hits. The
[specification](../../../../agda-oxide/jit/eval/transport_prefix.agda)
shows that any probe limit preserves the modeled result given stable
reads and valid hit evidence. It assumes the guard's evidence.

Comparison 2 uses the [same root keys](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison).
All seven roots kept the rings cold. Allocated bytes were identical
within each pair. Three completed roots had byte-identical standard
output. Four exhausted roots agreed on all stop counters.

| Root | Pairs | Instructions | Peak RSS |
| --- | ---: | ---: | ---: |
| GroupPath (g) | 1 | +0.014% | +0.70% |
| Hexagon (h) | 1 | +0.048% | −0.03% |
| Pentagon (p) | 1 | +0.047% | +0.07% |
| Woset (b) | 3 | +0.451% | +0.19% |
| Subst (s) | 3 | +0.049% | +0.09% |
| DistLatticeSheaf/Base (c) | 1 | +0.083% | −0.21% |
| Quiver/Reachability (q) | 1 | +0.010% | −0.64% |

The first pair on b and s showed +0.95% and +1.05% instructions.
Two additional pairs reduced the median differences. Cross-binary
differences even on inputs that never enter lookup make the small
whole-process change on Woset inconclusive.

Comparison 3 records individual Woset pilots. Two four-entry variable
rings (`narrow`) retained 1,033,747 hits. A single shared ring
(`pooled`) retained 1,032,494. Newest-first search (`recent`) retained
the same hits. Omitting all variable entries (`general`) lost 450,616
hits and increased instructions 1.32% against the pilot baseline.
An array of unboxed records (`flat`) saved 43,326,888 allocated bytes
against `recent` but retired 315,770,752 more instructions. Keep the
immutable versions.

## Reproduction

Use disposable archives of `16db558b` and `c9bbcbf0`. Apply the four
private driver patches from the [previous instructions](../2026_12_15_eval_jit_warmup/README.md#reproduction)
to **both** archives. Omit the previous EvalJIT overlay. The archives
already contain the two library revisions. Use the same Cubical
checkout, pinned OxCaml, Dune release build, one native worker and
`/usr/bin/time -lp` on macOS arm64. The machine ran other work.
Use `TRIAL=peak` for measurements. Collect counters separately with
`count` and check ordinary execution with `verify`.

Apply each diagnostic patch separately to a fresh copy of each
driver archive. Rebuild and run Woset Simulation with `TRIAL=count`.
Use [visits.patch](visits.patch) for examined slots, occupied slots
and installations. Use [drop.patch](drop.patch) for the five sample
fields after the variant in [drop.csv](drop.csv).

For [survey.patch](survey.patch), save standard error as
`before.log` and `after.log`. A `size` row gives the owner, visit,
occupied count and five word counts in the order above. An `event`
row gives the owner, visit, normalized ring, slot, installation age,
ticks and remaining fuel. Age zero installs. Age one hits the newest
entry. Odd ring identifiers mark variable pairs. The trace covers
128 owners and 250,000 visits per owner, sufficient for all 75
owners in both samples. Recreate the lifetime table in a survey archive.

```sh
ocamlopt -O3 residence.ml -o residence
./residence before.log after.log
```
