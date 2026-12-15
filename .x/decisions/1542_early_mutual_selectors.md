# 1542. Keep earlier functions in a datatype's mutual positivity check

Agda 2.8.0 with `--safe --without-K` rejects this block with
`NotStrictlyPositive`. All four Agda Oxide evaluators at `7cd18aa94`
accepted it in 58 steps.

```agda
open import Agda.Builtin.Bool using (Bool; true; false)
data ⊥ : Set where
mutual
  F : Bool → Set → Set
  F true X = X
  F false X = X → ⊥
  data D : Bool → Set where
    c : F true (D false) → D true
```

The selected clause is the identity. This example establishes a difference
in conservative checking. It demonstrates no contradiction. Agda considers
the second argument of `F` in both clauses while checking the block, so the
occurrence to the left of the arrow counts even at `true`.

## Which functions participate

The header pass installs signatures and datatypes in source order.
An earlier function can carry a negative occurrence through an argument
without ever mentioning the datatype in its body. Include such functions
from the current positivity group in the existing reachability search.
A completed function outside the block has already advanced the start of
the group. Preserve the old rule for earlier module copies and lifted lets,
which can be created without a corresponding signature in this block.

[Positivity](../../agda-oxide/semantics/elab/datatypes/positivity.ml) reuses the
existing bounded range of global identifiers and the already collected
references. Only functions connected to a datatype enter the graph.
The existing traversal charges apply to any additional edges and clauses.
No new scan of earlier groups or increase to the work budget is needed.

The [tests](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml) check
both choices of the selector and its diagnostic in all four modes. Both
Agda and Agda Oxide accept replacing the second clause with `Bool → X`
or completing the original selector outside the mutual block. The mutual
positive case succeeds at 84 steps and reports `Resource` at 83.
The tests also check variance stored for a later use of `T D` and a
selector copied by module application before the datatype. Whether other
generated definitions need explicit group membership remains open.

## Cost on accepted inputs

On Darwin arm64 with OxCaml 5.4.0+ox, alternate five pairs of processes
before and after the change. Each process checks the same four-declaration
input in all four modes 250 times after ten warmup rounds. Sum CPU time
around `Check.run` and measure reference allocation with
`Gc.allocated_bytes` per call.

| Selector | Steps | Bytes | CPU ms per 1,000 checks |
| --- | ---: | ---: | --- |
| Mutual positive, before | 58 | 156,032 | 96.877, 91.699, 94.124, 104.344, 102.708 |
| Mutual positive, after | 84 | 160,608 | 91.945, 94.445, 101.479, 105.223, 107.316 |
| Completed, before | 58 | 153,768 | 99.238, 89.524, 96.318, 89.653, 89.370 |
| Completed, after | 58 | 153,768 | 98.332, 94.281, 86.297, 96.202, 89.187 |

Checking the additional function costs 26 steps and 4,576 bytes here.
Median CPU time increased by 4.8% for the mutual input and 5.2% for
the completed control. On all 26 pinned PLFA modules in all four modes,
each of the 104 results retained its declaration count, step count and
allocation. A single pass took 59.20 CPU seconds before and 68.94 after.
These timings include concurrent workstation load.

In five more alternating pairs, `/usr/bin/time -lp` measured the entire
process for 250 rounds without warmup. For the mutual input, median
retired instructions increased from 889,045,398 to 908,779,160 and median
peak memory fell from 13,894,040 to 13,779,328 bytes. For the completed
control, median instructions fell from 875,397,914 to 874,208,017 and
median peak memory stayed at 13,861,296 bytes.
