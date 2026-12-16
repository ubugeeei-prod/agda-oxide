# 2281. Share the spine of a stuck application

After [2280](2280_record_arguments.md) the integer group action still
took over 107 million steps. A diagnostic build attributed 45,330,623
steps to constructing application spines for retained calls. Some
of those calls had just constructed the very same spine for the
underlying partial or blocked function.

In the existing retained-call branch, try to borrow a partial or
blocked application's spine. Require the same global, at most sixteen
arguments, one application cell per argument in reverse order and
physical identity of every unobserved operand. A recursive call to
the same definition can have different arguments. A cached value
can also have equal but separately allocated inputs. Fall back to
the charged construction on every miss. Sharing an immutable list
avoids that construction entirely. The retention tick still bounds
the fixed-size check. No result or assignment is cached for longer.

The Agda specification proves that consuming the entire spine with
this ordering gives the same list as building it. Native tests check
sharing at the length limit, fallback above it, wrong order, excess,
missing and projected inputs, and exhaustion one step short. The
existing Relay control now needs 3,092 steps instead of 3,095 in
all four modes. Both binaries rejected one fewer than their respective
minimum. Keep the negative controls for the solution check.

Agda 2.8.0 double-checked eval_sealed and all four modes accepted its
67 declarations. After merging ee367eb7e, 3,061 core, elaboration and
upstream fixture cases passed. The [measurements](../bench/history/2026_12_16_stuck_spines/README.md)
include the slower IntMod runs. Can a projection avoid retaining a
call altogether when it immediately discards the outer wrapper?
