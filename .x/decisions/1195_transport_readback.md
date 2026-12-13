# Omit discarded call spines when closing transport lines

In the Cubical GroupPath comparison for `InducedGroupPathFromPres·`,
the checker repeatedly closes the families used by a dependent pair's
second projection. A diagnostic build sampled both individual steps and
bulk charges at intervals of 524,288 steps. Near the default limit,
many observations were inside `apply_global`, which copies arguments to
a spine for lossy inference. A separate stack sample during the same
construction showed `transport_second` reading these images through
`quote_line`.

An ordinary transport line reads the reduced image of every call.
Its result is syntax. Building a new inference spine cannot contribute
to that syntax. Keep the same lossy reduction rules and all argument
evaluation. Skip the redundant spine construction and the associated
charges during this read only. When applying an existing retained call,
apply its image to the new argument. The source call stays intact.
Keep the ordinary path when operand capture or rewriting is active.

The outermost line read owns the flag. Nested reads inherit it. The
owner restores it on return and on exceptions. While reading, suppress
reuse and publication of record openings and split observations. These
can otherwise carry values without their inference spines back to the
caller. A fork starts with a fresh scope. Signature quotation outside
the line still sees the full original calls, including discarded arguments.

Tests in all four evaluators cover a newly evaluated identity call and
an existing function call applied under a binder. They check the exact
image, the remaining reduction charge, retained signature syntax after
each read, and restoration after step exhaustion. The
[measurements](../bench/history/2026_12_14_transport_readback/README.md)
cover the first previously blocked declaration. Ordinary quotation
outside line closure stays unchanged. Expanding the shortcut there
raised peak RSS on the 138-line prefix in exploratory runs.
