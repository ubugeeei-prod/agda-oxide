# 1596. Group the elaborator's build declarations

Keep the installation list in `dune` and include the expression libraries,
declaration libraries and test definitions in their original order. This
splits 1,113 lines into 43, 411, 347 and 315 lines without changing the
OCaml library boundaries, compiler flags or test executables.

The dependency audit reads top-level static includes relative to their
owner. It keeps that owner's directory for dependency checks and rejects
nested includes and parent traversals. The instrumentation mirror disables
allocation checking for included `.dune` files as it does for `dune`.

On c714a7b5a the 109,596 bytes from `dune describe external-lib-deps` matched
before and after. The dependency audit, eight policy cases, eleven mirror
cases and scoped formatting passed. The policy tests include a forbidden
dependency in an included file and a nested include. Dynamic rule generation
continues to use the existing Dune mechanism.
