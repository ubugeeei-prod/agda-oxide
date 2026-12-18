# Reject instance candidates with incompatible family heads

In Equality's `TC-monad`, instance search compares `M i` with a wrapper
record at a fresh index. Earlier constraints already force `M Bool` to
have the postulated head `TC`. The wrapper candidate remained suspended
because its module parameters could not escape into the solution.

Check both the original context and the context under one binder. A
defined datatype head in a trial cannot become another defined datatype,
a postulate or a rigid local by substituting an argument for the fresh
index. Require the same family metavariable and the same outer variables.
Retain the guards for rewrites, operand capture and guarded equations.

Agda 2.8.0 and the release build select the postulated or local family in
the two reduced cases. Both reject two remaining witnesses of the same
type. The pinned module passes all four modes. The control mean changed
from 1.0075 to 0.9150 seconds of user CPU with substantial concurrent
load. This does not establish a speedup.

See the [control measurements](../bench/history/2026_12_19_instance_family_heads/README.md).
