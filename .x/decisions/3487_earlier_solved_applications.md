# 3487. Inspect earlier solved applications during termination checking

After [preserving solved inputs](3486_solved_constructor_inputs.md),
checking the recursive calls of `PLUS-interpretation` still expanded
a proof embedded in an inferred argument. Its raw syntax exceeded
the short shape scan but mentioned only completed definitions.

For an ordinary solved application under unique inference, reuse
the bounded instance scan before expanding its value. Inspect the
environment, arguments and solutions against the earlier of the
group start and the completed prefix. Any possible reference,
unresolved input or exhausted scan still takes the ordinary path.
Keep rewriting, operand capture and cubical checks unchanged.
The regression checks a decreasing call and rejects a direct loop
and a loop inside an inferred argument. Can both C-Spaces indices
now finish with the original checker limits? See the
[measurements](../bench/history/2026_12_22_earlier_solved_applications/README.md).
