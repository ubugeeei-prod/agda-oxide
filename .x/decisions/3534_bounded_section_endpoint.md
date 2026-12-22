# Recover a bounded section level from an independent equality

In TypeTopology's `Ordinals/Exponentiation/Taboos.lagda`, the section
in `I₃` leaves a bound of the form `m Γ x ⊔ i = i`. That bound alone
does not determine `m`. Checking an application also gives an exact
equation `m Γ record = alias Γ` where the solved alias reduces to `i`.
Waiting until the outer declaration ends duplicates this constraint in
later record comparisons and exhausts the checking budget.

After ordinary retries stall in lossy inference, scan at most 512
equations for a section with a fresh final variable. Inspect at most
128 equations for an independent record endpoint in the same rigid
prefix. Require a current, unguarded equation and an unfrozen,
unassigned section. Try the constant level transactionally and check
both original equations by conversion. Leave the queue intact and retry
it normally. Keep the existing final check for two joined expressions.

The [specification](../../agda-oxide/semantics/elab/constraints/metas_section_levels.agda)
checks the constant candidate and uniqueness among constants.
The native tests cover all four evaluators, mismatched or missing
evidence, guarded and same-origin equations, search limits and replay.

A diagnostic replay reduced 431 postponed equations to 94 after
the assignment and retry. The release reference run with
`OCAMLRUNPARAM=o=25` now reports an unsolved argument at 662:37 in
`I`. This does not count as a package success.

See the [control measurements](../bench/history/2026_12_22_bounded_section_endpoint/README.md).
