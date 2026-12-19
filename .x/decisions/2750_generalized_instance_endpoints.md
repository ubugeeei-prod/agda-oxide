# 2750. Wake endpoint constraints before settling generalized instances

The relation in `sym (ua e)` in Cubical Mini's Structures.Base is
unknown when the checker searches for a reversal method. Matching the
path candidate exposes a family. The equations for its two occurrences
can still be blocked until the original argument and expected type
identify that family.

Keep carrier level inference first. Within the reversible trial, wake
the existing equations blocked on newly solved variables before retrying
the candidate's private queue. The original queue remains owned by the
caller. Generalized goals still require the private queue to settle
completely. No extra search pass or new assignment rule is needed.

A reduced example with a generalized action now agrees with Agda 2.8.0.
Both checkers reject the unreversed argument and two competing methods.
See the [package control](../bench/history/2026_12_19_cubical_mini_structures/README.md).
