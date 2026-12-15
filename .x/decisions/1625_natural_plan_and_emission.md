# Separate natural plans, Cranelift emission, and specification topics

The natural runtime owns entry admission, artifact limits, allocation, and
execution. Its plan module owns the shared instruction and control-flow
representation and reentry limit. Its emitter consumes a plan and finishes
the Cranelift builder through the requested native operation.

The original specification module re-exports the same declarations from
six modules covering plan transitions, loop emission, fuel, strides,
recurrence schedules, and word representations. The install rule includes
each dependency. Agda 2.8.0 and the four Ag2O checking modes accept all seven
files.

All 103 natural runtime cases pass in the pinned native suite. The arena
and wide-state CLI witnesses emit byte-identical objects and CLIF before
and after the split. Their JIT values, arena and recursion exhaustion
statuses, and rejection of a 64-word state also agree. Across 17 paired
Darwin CPU-time samples per artifact and workload, median changes ranged
from −0.148 ms to +0.138 ms.
