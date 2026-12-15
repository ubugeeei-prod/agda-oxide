# Preserve local submodule parameters across a public open

Inside a parameterized module, opening M public using (module R)
should still allow a following local open R r. A public open marked
the local projection as foreign and cleared its parameter count.
This discarded the receiver needed to check the application.

Keep the filtered, possibly renamed submodules locally. Use the
[foreign view](0203_module_reexport_parameters.md) for exports to
prevent a later application of the enclosing module from consuming
the independent parameters of M. The ordinary name merge and its
duplicate checks remain shared. Treat opens, imports and opened
module aliases alike.

Agda 2.8.0 and the checker accept local projection through an explicit
selection, a renaming and a private open. Both reject a natural in
place of the receiver and an extra explicit parameter. The earlier
[applied module tests](0576_reexported_applied_submodules.md) pass.
A consumer opening the same record via an applied import can still
lose its parameters. This is separate from local scope.

[Logical relation and control measurements](../bench/history/2026_12_15_local_module_exports/README.md)
