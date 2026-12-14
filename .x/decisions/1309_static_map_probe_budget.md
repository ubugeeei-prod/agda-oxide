# Prove the placement-probe budget of Static_map exact

[`static_map.mli`](../../lib/static_map/static_map.mli) documents a
placement-probe limit (`max_probes`, default 1,048,576) and bounds on the
seeds and displacements the builder tries. `Search_exhausted` reports
either limit. [`1300`](1300_static_map_admission.md) left the budget and
`Search_exhausted` unmodeled.

## Model the search once and give it two meanings

`layout` in [`static_map.ml`](../../lib/static_map/static_map.ml) keeps a
single `probes` counter for the whole build. `fits` checks `!probes = 0`
before each slot test and then decrements it. `Probes.Prog` writes the
search as a program of slot tests:

* `try-displacement` is `fits`, one test per key in link order, stopping
  at the first taken or proposed slot.
* `seek-displacement` tries displacements in order. Running out
  (`displacement_limit`) is `Retry`.
* `place` takes the buckets in order. A one-key bucket takes the next empty
  slot without a test.
* `try-seeds` takes the seeds in order. Running out (`seed_limit`) is
  `Search_exhausted`.

`run` threads the counter as `layout` does. `cost` counts the tests with no
limit. Slot-test outcomes are taken as given. The hash functions, the slot
state behind each outcome, and the bucket sort are not modeled.

* `continue-charge`, `run-exact`: for every program and budget `p`, `run`
  returns the unbounded result with `p - cost` probes left when
  `cost ≤ p`, and stops exactly when `p < cost`. The budget never changes
  a result. It only refuses.
* `within-budget`, `past-budget`: the two cases separately.
* `build-placed`, `build-over-budget`: a build succeeds exactly when the
  seeds yield a placement within the budget. Every refusal is
  `Search_exhausted`, from the counter or from running out of seeds.
* `singles-free`, `singles-placed`: buckets of one key need no test, so a
  budget of zero places them.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (364 definitions). ag2o rejected two
mutations: an empty counter that lets a test through, and a one-key bucket
charged a test. A new case in `static_map_test.ml` finds the least budget
that builds a 40-key table. It requires `Search_exhausted` for every smaller
budget and a complete table for each of the next 64 budgets.

These are specification proofs about an abstract search and an executable
conformance case. They do not show that the OCaml loop refines the
program model, and they do not cover the sort or the hash functions.
