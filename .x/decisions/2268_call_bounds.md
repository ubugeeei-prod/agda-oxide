# 2268. Key live transport bounds by the shared result

[2267](2267_nested_calls.md) retains the original arguments of each
application, even when the reduction can share a result. The live
transport bound walks that result. Keying its table by the fresh
wrapper misses a previous walk of exactly the same subtree.

Drop one call wrapper for the existing live bound table. Keep an
immediate suspended field wrapped. A bare suspended field contributes
its original spine, whereas forcing a call still has to observe the
projected function. No change to the rigid traversal or to sharing
across solution states.

A four-mode regression used to spend 257 steps on the second walk.
It now spends one. Another result still costs 257 steps, as does
revisiting the original after scope exit. A deliberately incomplete
suspended field tests that the bare bound cannot mask the forcing
error. All 3,049 core, elaboration and upstream fixture tests passed.
The unchanged transport scope model passed Agda 2.8.0 and the four
local modes. Its merge lemma assumes a correct completed bound.

[Measurements](../bench/history/2026_12_16_call_bounds/README.md)
include higher peak memory on GroupPath. Can we retain just the
costly arguments while reaching the default budget?
