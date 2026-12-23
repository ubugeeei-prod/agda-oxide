# Recheck record builder arguments after solving

A trial for the natural transformation in Diagram.End.Fubini solves
three inputs of a 16-argument application. The comparison then expanded
the proofs of the transformation. A diagnostic build spent 9,466,962
steps in this trial. Immediately after inference the full argument
comparison took 25,629 steps and found the inputs equal.

Apply [congruence after assignment](3832_dependent_builder_recheck.md)
only if inference solved something without adding metas or leaving
a new delay. Require the same constructor with at least three fields.
Reuse the [wrapper restrictions](3826_wrapped_builder_arguments.md)
for the completed builder and its operands. On identical heads inspect
the complete spines directly with a 131,072-step probe, including
positions skipped by polarity. A mismatch or replay request still
requires the ordinary image comparison. Keep trial rollback unchanged.

The regression uses a comparison engine that rejects the image fallback.
Before the change the equal application failed. Afterward all four
modes inferred the shared argument and declined an unequal unused
argument, undoing the assignment. Release passed 462 unifier cases.
The incremental check passed 804 safe specifications and 9,542 native
tests. The new dependent proof was also checked separately.

Both release checks still stop at 105:79. The diagnostic run reaches
another instance of composition with about 18.8 million steps left,
up from about 9.3 million. How much of the remaining expense comes
from rechecking the same functor laws?

See the [control measurements](../bench/history/2026_12_24_builder_input_recheck/README.md).
