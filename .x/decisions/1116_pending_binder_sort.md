# Use a pending binder's known sort

At Group.Free line 445 a local function splits on a higher inductive
type before its final domain is solved. During deferred local checking,
accept evidence from a universe obligation on that exact binder meta
at its original application arity. Exclude projections. Check the
codomain under a fresh variable and retain the obligation so the
eventual domain must pass the ordinary check.

The clause tests cover the split and a strict target. Unknown target
sorts remain unsupported.
[Free group checks and measurements](../bench/history/2026_12_13_free_groups/README.md)
