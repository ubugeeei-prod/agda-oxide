# 2210. Recover the domain of an overloaded action

An operator section such as `(e ⁻¹) $_` has two instance searches.
The inverse determines the type on which application acts. If the
usual search cannot expose the next binder, check for a pending
instance argument applied to the subject. Search for that evidence,
retry equations and ask for the index of the outer action again.
Do this only for an explicit unnamed operand in Cubical mode.

After generalization a notation instance can reveal the record type
of a binder. A later goal in the same pass may depend on two fields
of that record. Replay pending equations between these goals when
the earlier deferred search succeeded. Preserve ambiguity and missing
instance diagnostics. The last goal has the ordinary end-of-pass retry.

[Checks and measurements](../bench/history/2026_12_16_mini_equivalences/README.md)
include an upstream difference with optional double checking.
Sigma/Properties and Pi/Properties have separate remaining blockers.
