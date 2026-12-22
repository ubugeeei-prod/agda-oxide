# Keep colliding applications in large polarity walks

In the [helper analysis](3543_forwarded_helper_masks.md), alternating
applications can share a shallow hash but have different dependencies.
With one slot per hash they repeatedly evict each other. After at least
1,024 applications and 65,536 charged steps, widen the scratch table
to 4,096 buckets of eight entries each. A lookup compares physical
term and slot-list identity plus binder depth, and charges one step
on success. A miss stores the completed result in the table it read,
even if a nested call has since replaced that table. There is at most
one such replacement and no sharing across analyses.

The new depth-21 example fails the 80,000-step assertion at `f2368927d`.
Measuring the same test with the assertion replaced by a counter gave
277,211 steps before and 65,737 after in each evaluator, with the same
mask of 0b010.

The default budget still runs out on `Ordinals.ArithmeticReflection`.
A diagnostic run with wider buckets reached multiple expensive analyses
of the same completed helpers. Can their results survive across calls
without carrying them over a rollback?

See the [control measurements](../bench/history/2026_12_22_alternating_polarity_applications/README.md).
