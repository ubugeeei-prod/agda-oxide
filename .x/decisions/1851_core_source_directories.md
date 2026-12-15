# Group core sources by library

The kernel exposes Term, Eval, Rename, Unify, and Print as separate
libraries. Put each library's implementation, specification, and tests in
a matching directory under `agda-oxide/semantics/core`. Keep the Core
compatibility module, specification, and smoke test at the parent path.

Use Dune's [unqualified subdirectories][dune-subdirs] from the parent
`dune` file. The libraries still use the same module names, dependencies,
compiler flags, and test entrypoints. Each installed Agda specification
keeps its existing filename in `lib/agx-semantics`.

The evaluator umbrella imports `eval_levels`, which uses Unify's level
order and completeness specifications. Give those two evaluator files
the unifier directory when invoking upstream Agda. Include that directory
in their stamp inputs and schedule evaluator and unifier proofs serially
because checking an import can write its interface. The local `@@self`
rule checks the evaluator files in their own batch so that the extra
include and sandbox dependency apply only to that directory.

Update the editor workload and HIR conformance paths to follow the moved
sources. The proof and checker sources retain their original bytes.

The move preserves all 154 source blobs and 50 core proof destinations.
The OxCaml library archives and interfaces use their existing install
paths. Dune records the new directory segment in the installed OCaml
source paths. Core unit tests, the proof stamp and rule tests, `@@self`,
and both moved HIR cases exercise the new layout.

[dune-subdirs]: https://dune.readthedocs.io/en/stable/reference/dune/include_subdirs.html
