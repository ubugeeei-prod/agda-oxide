# Overlap resolution is order-independent when overlap is transitive

[Decision 0487](0487_instance_choice_order.md) left open whether Agda's
incremental overlap resolution depends on the order of the candidates when
its overlap relation is transitive. It does not. Without transitivity it
does, and pinned Agda's procedure gives order-dependent answers on a
three-candidate table.

## The procedure

Module `OverlapInsertion` of
[`instances.agda`](../../agda-oxide/semantics/elab/constraints/instances.agda)
transcribes `resolveInstanceOverlap` from Agda 2.8.0
(`src/full/Agda/TypeChecking/InstanceArguments.hs`, tag `v2.8.0`).
`resolve_overlap` in `instances.ml` follows the same steps. The parameters
are `overlaps n o`, Agda's `doesCandidateOverlap n o`, and `overlapping`.
`run` folds `insert` from the right over the table, as `foldrM` does. A new
candidate is skipped when a guard overlaps it. Otherwise `insert-new` walks
the surviving candidates:

- When new overlaps old, old is dropped. It becomes a guard unless new is
  not overlapping and old is. The comment in Agda's source says the
  opposite of what this condition does. The model follows the code.
- When old overlaps new, insertion stops, unless new is overlapping and
  old is not. In that case new becomes a guard and removes the old
  candidates it overlaps.
- Otherwise old is kept and the walk continues.

## What is proved

Module `Exact` assumes that `overlaps` is irreflexive and transitive.
Agda's relation is irreflexive because it requires strict specificity.

- `dominated`: every candidate of a finite table is a top candidate, which
  no candidate of the table overlaps, or is overlapped by one.
- `walk-sound`, `walk-keeps`, `walk-adds`, `walk-guards`: describe
  `insert-new` against a list of top candidates. When some old candidate
  overlaps new, transitivity shows that new overlaps no top candidate, so
  stopping early loses nothing.
- `insert-invariant`, `run-invariant`: the surviving candidates are exactly
  the top candidates of the table read so far, and every guard comes from
  that table.
- `resolve-sound`, `resolve-complete`: a candidate survives exactly when it
  is in the table and no candidate of the table overlaps it. This is the
  rule of `InstanceChoice` from 0487 with every candidate fitting.
  `resolveInstanceOverlap` only sees fitting candidates.
- `resolve-order`: two tables with the same members, in any order and with
  any repetition, have survivors with the same members.

The survivors come out in a different order than the table, so the result
is a statement about membership. `dropSameCandidates` then needs every
survivor to be the same as the first, which depends only on the members
when sameness is an equivalence (`classify` in 0487).

## Counterexample without transitivity

`OverlapExamples` evaluates the procedure on three candidates:

- 0 is the most specific and has no pragma.
- 1 is `OVERLAPS`.
- 2 is the most general and has no pragma.

0 overlaps 1 because 1 is overlappable, and 1 overlaps 2 because 1 is
overlapping. 0 does not overlap 2, since neither pragma applies, so the
relation is not transitive. With the table `2 ∷ 0 ∷ 1`, inserting 0 drops
1 without keeping it as a guard, because 0 is not overlapping and 1 is.
Then 2 survives beside 0 and the goal is ambiguous. In the other five
orders, 1 drops 2 first, and 0 is the unique survivor. A brute-force
search of the same transcription found no order dependence for transitive
relations on up to four candidates. It also found that keeping the guard as
the source comment describes removes the three-candidate counterexample,
but not every four-candidate one.

## Scope

The model omits the incoherent and record-field shortcuts, the final
`sinkIncoherent` step, and how specificity and fitting are decided. It
also omits irrelevant goals. This is a specification proof about a
transcription of Agda's procedure. It is not a proof about Agda or
`instances.ml`.

## Conformance test

The `instances_test.ml` case "should depend on the order as the overlap
insertion model does" declares the three candidates of `OverlapExamples` as
postulated instances: `most : D (D ℕ)`, `middle : {a : Set} → D (D a)`
marked `OVERLAPS`, and `anything : {a : Set} → D a`. The goal is
`D (D ℕ)`. Pinned Agda 2.8.0 accepts five declaration orders. It reports the
order `anything`, `most`, `middle` as unsolved with the candidates `most`
and `anything`, the survivors the model computes for the table
`2 ∷ 0 ∷ 1`. agx gives the same six answers. So Agda's candidate table
follows declaration order for these postulates, and the counterexample is
observable in pinned Agda. This is a conformance test on six programs, not
a refinement proof about `instances.ml`.

## Differential test

`resolve_overlap` now delegates its insertion step to
`insert_overlapping`, which takes the overlap relation and the
overlapping flag as arguments. The `instances_test.ml` case "should
resolve every small overlap relation as the insertion model does"
compares it with a clause-by-clause OCaml transcription of
`OverlapInsertion.resolve`. It covers all 1,901,462 irreflexive,
asymmetric relations and flag assignments on up to five candidates, and
so every declaration order of those candidates. Three hand-made mutants
of `insert_overlapping` fail the instances tests. This is an exhaustive
executable comparison on small inputs, not a refinement proof. The
transcription is checked against the Agda model by reading only.
