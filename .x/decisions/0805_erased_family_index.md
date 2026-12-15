# Locate the unsolved argument at the use of F

[CI at 6d026a19](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48972617554)
caught a stale diagnostic position for Issue5058b after the
[postulate change](0798_rigid_postulate_arguments.md).
The previous checker reported the omitted type of `p` in the declaration
of `F` at 13:9. Export the first 13 lines of Issue5058b as a standalone
module. Agda 2.8.0 with fresh interfaces and agx both accept that prefix.
The [generalization test](../../agda-oxide/semantics/elab/constraints/generalization_test.ml)
keeps it as a positive control.

In the full fixture Agda first reports the blocked equation for `x`
and then an unsolved metavariable at 16:8, where the erased argument
is used. The reference, cached, native and projection evaluators
all accept the prefix and report an unsolved implicit argument at
16:8 in the full file. Retain both upstream error codes and pin the
native diagnostic at that exact location. agx does not print the
separate blocked equation.
