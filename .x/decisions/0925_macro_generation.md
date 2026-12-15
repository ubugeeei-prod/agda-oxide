# Track a fresh macro auxiliary within its creating run

The [reduced macro](../bench/history/2026_12_13_package_coverage_066084a8/README.md#auxiliary-definitions-in-macros)
uses `freshName`, `declareDef` and `defineFun` to build an auxiliary.
Apply the [generated declaration guards](0613_generated_declarations.md)
per run and global identity. A fresh name may go unused. A successful
function declaration removes its reservation and adds an obligation to
provide a body. This differs from a name listed on `unquoteDecl`, which
already carries an obligation at entry.

[MacroGeneration](../../agda-oxide/semantics/elab/reflection/metaprograms.agda)
models each name's operations in order. Run identifiers stand for
ownership of the generation tables. The checker accepts exactly the
valid state transitions and final states. From an empty state the only
accepted histories are empty, a single reservation, or a reservation,
declaration and definition by the same run. Inserting operations for
another global anywhere preserves the history. In the two-helper example
defining the second function leaves the first pending.

Agda 2.8.0 with safe mode and double checking and all four safe agx
evaluation modes verified the specification. It assumes fresh identities
and successful signature and body checks. The proof concerns per-name
tracking. It does not verify mutable table updates, obligation enumeration,
metavariable solving or rollback under `catchTC`.
