# Shorten the captured graph bucket hash

At the default 100-million-step limit, `Slice/Family.lagda` exhausted its
checking budget. A sample of this path on `0b78366be` attributed 573 of
790 stacks to hashing captured values in the graph comparison. The
[OCaml hash parameters](https://ocaml.org/manual/5.4/api/Hashtbl.html#VALhash_param)
bound the breadth-first walk used to pick a bucket.

Use 32 nodes in the bucket hash. A hit still requires the two ordered
physical identities. Keep the same graph probe, depth limit, entry
admission, bounded buckets, scope cleanup and charge per comparison.
Changing the hash can redistribute collisions and change which completed
pairs survive within a bucket. In the diagnostic sweep, width 16 consumed
10,611 extra steps on `UF/Pushouts.lagda`. Width 32 consumed 2,470 extra
steps there and in `UF/SequentialColimits.lagda`. The Rationals control
used the same number of steps throughout the sweep.

On pinned OxCaml 5.4.0+ox, ordinary builds from `cfa0a1614` report
byte-identical output and diagnostics. `Slice/Family.lagda` reaches the
same resource error, with median user time of 6.344 before and 3.895
seconds after and 74.60 versus 45.28 billion retired instructions. The
original Pushouts and SequentialColimits roots retain their checked
definitions and show similar user time. Rationals had a slower user-time
median, 3.748 versus 4.120 seconds, across a shared-host run. Its separate
hardware pair retired 43.254 versus 43.243 billion instructions. See the
[full measurements](../bench/history/2026_12_15_capture_hash_width/README.md).

The native core alias passed, including 253 unifier cases, the saturated
bucket test that checks reuse and rejects a changed leaf, and the allocation
probes. Format and lint passed. The fixed checker limit remains 100 million
steps.

The [December 16 replay](../bench/history/2026_12_15_capture_hash_width/README.md#recheck-on-december-16)
on `8d89c4b1c` confirmed the instruction reduction on the exhausted
check, lower median instructions on the three completed checks and a
0.047% increase in the minimum successful Pushouts budget. A tighter
caller can now exhaust those extra steps. All 493 core cases including
260 unification cases passed. Reducing the repeated comparison work
in UF.Size remains open.
