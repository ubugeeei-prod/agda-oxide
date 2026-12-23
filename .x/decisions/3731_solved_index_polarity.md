# Read the inputs of solved index families during polarity analysis

A solution can be an index family applied to a large proof.
In SharpElementsCoincideWithSpectralPoints the indices of a
compact basis and of a slice family reduced to neutral applications.
Expanding them to compute polarity exhausted the checking budget.

In lossy inference, once a clause already uses every slot, a
solved argument cannot add another one. Bound the test at the same
32 slots as the existing solution check. Otherwise, when the
outer walk has collected uses already, retain the checked call
of a completed unsealed family with an applied neutral result.
Walk its arguments with the existing polarity rules. Keep ordinary
readback in general instantiation, under binders, during rewriting
and operand capture, and for cubical and other inference modes.

A regression over an applied variable with 128 domains exceeded
the test budget on the parent. The new check counts the index in
fewer than 128 steps in all four modes. General instantiation
still returns the entire expanded image. The release suites
passed 228 evaluation and 429 unification cases on b15e8db7c
with this change. The unification suite also passed 432 cases
after integrating the pruning refactoring.

The same isolated release checked all 964 definitions of the
TypeTopology root in each mode. Peak RSS ranged from 365,576,192
to 366,690,304 bytes. The previous external memory stop is not a
completed run to compare times against. Record the package result
separately after checking the combined revision.

See the [control measurements](../bench/history/2026_12_23_solved_index_polarity/README.md).
