# Keep lossy inference for long calls with equal rigid images

In the Fubini experiment, skipping argument inference for long calls
returning the same variable or a pair reduced one comparison from
9,450,984 steps to 899,647. This shortcut loses assignments.

The regression uses a six-argument selector. The selected clause
returns the second argument, while the fallback needs the first.
When the two images are the same variable, the first input must
still be inferred. An attempt to equate it with a different variable
must then fail. This distinguishes [bounded inspections](3840_bounded_pair_images.md)
from [solving trials](1085_lossy_unification.md).

The experimental bypass failed at the assignment assertion. All
463 release unifier cases passed with the original solving rule,
including all four modes for the selector. Can repeated openings be
shared within one assignment state?
