# Select nested record parameters before opening a line

## Why this work repeats

[The preceding profile](2452_domain_lines.md) pointed at fresh-variable
bounds during conversion between Glue comparisons. In the same late
interval of Cubical Woset, all 10,030,424 observed openings occur
after a solve. The outer table still describes 65,568 solves. The
checker now has 65,569. The original table has to remain available
for rollback. Admitting a new opening under the old stamp would let a
trial publish a result for a different assignment.

Two sources of repetition have different remedies. Some large values
recur by identity across lines. Other values are fresh closures created
by opening a record, taking one type parameter and closing it again.
A table keyed by the identity of the new closure cannot avoid that
construction.

## Reuse completed bounds in one solution state

[The walker](../../agda-oxide/semantics/core/eval/eval_limits.ml)
preserves the initial delay, the local four-slot bucket and the cost
threshold for promotion. In a unique comparison after 4,096 steps
and a solve, only promotion to 256 entries can attach a previous
full table. Keep one such table in the record-line scope. Guard it
by the solve count and the retraction count. A retry can reach the
same count after assigning a different value. Disable sharing under
capture and rewriting. Rigid queries keep their own walk.

Each lookup checks at most four physical keys. A hit pays for one
visit including the depth check. Only a completed subtree can publish
its own bound from zero. Save and restore the enclosing active table
on either exit. Drop the borrowed table at the end of the comparison,
including failure. A fixed number of references can still keep a large
graph live. [The measurements](../bench/history/2026_12_18_record_openings/README.md)
include peak RSS and an eager variant that reduces steps but increases
instructions and allocation.

## Select the original type line

[Record projection](../../agda-oxide/semantics/core/eval/eval_fields.ml)
can read the checked field plan before applying the family. Require
a lambda with a shared identity environment, unique inference, no
capture or rewriting and no parent projection. Both record heads
must be visible, defined and fully applied. The outer record must
admit eta and the projection name and position must select a checked
`Type_parameter`.

For a family λ i → R xs (S ys) zs, require each member of xs to be
an outer variable. Under i the outer slot n reads environment slot
n − 1. Instantiate the telescope in argument order through xs to
recover the universe of S ys. Preserve the ordinary bound, universe
quotation, base projection, face and transport. Pass λ i → S ys
with the original environment. Neither the values for zs nor a
second closure environment for S ys are needed. Unsupported cases
take the existing projection path.

The syntax walks follow at most 32 applications on each spine.
The shared environment bounds slot lookup. Instantiation, forcing,
quotation and transport remain budgeted operations. The bound walk
can still inspect captures. No new scan descends into the unused
argument syntax.

## Scope of the evidence

- [SolvedBounds](../../agda-oxide/semantics/core/eval/eval_limits.agda)
  proves freshness and component tests for a completed bound assuming
  fixed live contributions for the same value, globals and stamps.
  [Executable tests](../../agda-oxide/semantics/core/unify/unify_line_bounds_test.ml)
  exercise delayed reuse, a second solve, rollback at equal solve
  count and exceptional cleanup.
- [RecordParameter](../../agda-oxide/semantics/core/eval/eval_fields.agda)
  proves pointwise selection and preservation of the constant prefix
  used to compute the level. [Projection tests](../../agda-oxide/semantics/core/eval/eval_projection_test.ml)
  compare both endpoints and a fresh point with ordinary evaluation
  in all four modes. They also check a deep unused sibling, budget
  exhaustion and rejected shapes. These are local lemmas and executable
  examples. End-to-end refinement remains open.

Both decisions use facts available in one evaluation. Following
sections 9.4, 14.7 and 22.4 of the owner's *Dependent JIT Language
Specification v0.1*, keep them in the common evaluator. Neither
requires a learned EvalJIT trace or a RuntimeJIT change.

## Open question

After both changes the largest remaining family sample has the
shape λ i → f (primIMin j i). Across 418,792 calls in its hash
bucket, the bound walk alone takes 18,610,982 steps. How often
does the same f recur under the same assignments and face map?
Measure the identity and cost of its live captures before sharing
more data or proposing an EvalJIT specialization.
