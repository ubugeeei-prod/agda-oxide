# Give crowded batches larger minor heaps

A minor collection stops every domain. With more domains, one of them fills
its minor heap sooner and all the others wait more often. On a 32-CPU machine,
where a batch uses 32 workers by default, a batch took longer than with 16.

Beyond 16 workers, give each checking domain a minor heap of 4 Mi words, four
times the default of the pinned runtime. The root passes the setting to the
workers as a capability, because a minor heap belongs to the domain that sets
it. A process whose `OCAMLRUNPARAM` chooses `s` keeps that size.

At 4, 8 and 16 workers the larger heap saved no time, so those keep the
default. A single file is checked on one domain and is unaffected.

The cost is peak memory: 32% to 45% more in the measured batches. A smaller
limit on the default number of workers would save memory too, but it would
override what the machine offers, so `--jobs` stays the way to choose that.

[Measurements](../bench/history/2026_12_23_crowded_minor_heap/README.md).
