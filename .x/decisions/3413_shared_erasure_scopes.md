# Reuse completed erasure checks under matching local binders

Equality's bag equivalence proofs revisit inferred functions under
sibling binders. Reopening even a cheap closure can allocate a fresh
graph and prevent a much larger completed visit from matching.
The reference check previously exhausted its work budget.

At 65,536 visits start probing wide buckets and retain nontrivial
short openings in the same bounded table as expensive ones.
Reuse requires the identical closure and rigid level, charges a
step and observes the depth guard. Checking
the body still uses the current position and expected type.

For completed visits, track the lowest slot read as before. The
outer context is fixed during the walk. At equal levels, compare
every slot from the lowest local read through the end for equal
erasure and physically identical types. These are the only slot
properties the walk reads. Limit comparisons to eight slots, fall
back to a fresh visit for longer suffixes and propagate the lowest
read through hits. The tests change a quantity, a type and the
depth independently, and check short opening admission in all four
evaluators.

A trial starting both changes at 262,144 visits still exhausted
the reference checker on Bag-equivalence. Probing at 16,384 and
sharing at 1,024 worked but raised the peak resident size for
Function-universe by 4.2%. The intermediate cutoff checks all
1,009 definitions in all four modes and reduces that overhead.
Keep the limits, table capacities and diagnostic policy unchanged.

See the [control measurements](../bench/history/2026_12_21_shared_erasure_scopes/README.md).
