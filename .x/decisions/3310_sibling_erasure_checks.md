# Reuse independent erasure checks under sibling binders

In Equality's Modality.Basics, checking a single inferred argument
walks millions of subterms beneath sibling binders. Each sibling has
a new context even if the shared argument reads none of the new slots.

Within one erasure check, track the lowest slot read since the initial
context. An entry is independent of the caller's extra binders when
all such reads belong to binders opened in the entry itself. Propagate
the minimum on a cache hit too. Allow an independent entry at the same
depth in another branch. Otherwise require the original context.
All entries still require the same value, position and any expected
type inspected by the branch. Preserve the table size, single probe,
depth check, step charge and operand capture bypass from
[2763](2763_shared_erasure_checks.md).

The expanded test exercises both ordinary sharing and sharing beneath
arrows. Agda 2.8.0 with double checking and the updated checker accept
the usable final branch and reject an erased final branch. The status
proof models repeated updates only. This optimization does not by
itself establish a package success.

See the [control measurements](../bench/history/2026_12_21_sibling_erasure_checks/README.md).
