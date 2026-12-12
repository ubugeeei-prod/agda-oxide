# Infer a whole record path before eta comparison

Cubical v0.9 `Foundations.Pointed.Homogeneous` line 44 uses a square
to supply the domain of a substitution motive. Checking the flipped
square compares a blocked path application with a dependent pair.
Splitting the pair by eta first loses the equation that identifies
the path. The resulting projections alone do not determine it.

For a constructor of an eta record, try the existing
[assignment over consecutive fresh intervals](0844_nested_path_assignment.md)
before decomposing the record. Keep both orientations, ordinary scope and
occurs checks and the complete two-face trial per dimension. Failure
restores the candidate and resumes ordinary eta. The solver still
refuses to reconstruct a path from projected fields alone.

An independent path proof may leave postponed equations on the square's
faces. When the motive's domain is still unknown, retry pending constraints
before checking its lambda. The ordinary declaration boundary still
requires complete solutions.

Agda 2.8.0 with double checking and the four agx evaluators accept the
two safe reductions in `metas_test.ml`. Agda and agx reject a changed
record component, a repeated argument that would capture an interval,
each of two late face mismatches, and an incorrect path for the motive.
The unchanged module reaches line 65, where the first projection of a
transported pair blocks. No full module gain is claimed here. See
[paired controls](../bench/history/2026_12_12_record_path_assignment/README.md).
