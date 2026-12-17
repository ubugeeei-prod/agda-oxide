# Ruling out an incompatible local functor

Release builds `twoHeads` (aeef4b8bd) and `localHead` checked
Container.Traversable, Control.Monad.State, Tactic.Nat.Auto and
Tactic.Reflection.Equality together in fresh processes. The harness
used the agda-prelude source root, one job, compact diagnostics and
reference evaluation and compared the complete output.

[First](controls.tsv) and [repeat](repeat.tsv) measurements alternate
the builds in ABBA order. User CPU took 0.35–0.36 seconds in both.
The first changed run took 1.17 seconds of wall time with other work
on the host. The remaining runs took 0.37–0.39 seconds. Maximum RSS
reached 54,312,960 bytes before and 54,411,264 after. The observations
do not establish a speedup.
