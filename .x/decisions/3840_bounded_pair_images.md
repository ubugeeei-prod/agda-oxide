# Prefer pair fields and rigid applications during bounded inspections

During the first-order comparison of functors in Diagram.End.Fubini,
the optional inspection of their arguments repeatedly encountered
pair builders and projected operations. For example, the comparison
of two eight-argument product calls took over 220,000 steps in the
diagnostic build. Each image has only two fields.

For a bounded read during lossy unification, prefer ordinary conversion
of the images if the calls share a completed unsealed head with at least
six arguments each. Require the same two-field constructor or the same
rigid variable. Keep this choice outside cubical paths and require
retained calls. The bypass does not supply equality. It still requires
the fields or eliminations to compare in the enclosing inspection, with
its original replay flag and limit. Keep unbounded inspection and
[solving trials](1085_lossy_unification.md) unchanged.

The regression failed before the change. All four modes now check
the five- and six-argument boundary, both image shapes and the original
unbounded path. The release unifier passed 462 cases. The combined
check passed 804 safe specifications and 9,544 native tests.

The release run still exhausted the default budget. It got through
the argument at 105:79 and stopped at 105:36 in the enclosing proof.
Which nested comparisons require actual inference?

See the [control measurements](../bench/history/2026_12_24_bounded_pair_images/README.md).
