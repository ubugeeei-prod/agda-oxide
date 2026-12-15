# Hide captured parameters of instance projections

Stdlib-classes opens `Actionˡ ⦃...⦄ public` in an anonymous section
parameterized by `X`. A sibling section uses the copied projection
`g · x` through its own instances. At that use, `X` is an implicit
argument of the projection. The baseline assigned the written `g`
to an explicit carrier argument.

Close a record instance application that still projects over its
captured context using the projection closure rule from
[decision 0574](0574_hidden_projection_copies.md). Store the telescope
with its original visibility for module applications.

Agda 2.8.0 with `--double-check` accepts the reduced anonymous section
with an inferred or named hidden carrier. It rejects a carrier written as
an explicit argument. The checker now agrees on all three forms. The
[package and timing evidence](../bench/history/2026_12_15_instance_projection_captures/README.md)
records the original source and measurements.
