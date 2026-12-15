# Separate elaboration sessions from module loading

Keep [Elab](../../agda-oxide/semantics/elab/driver/elab.ml) as the public entry
point for root checks, import prefixes, highlighting and navigation.
[Elab_session](../../agda-oxide/semantics/elab/driver/elab_session.ml) owns session
construction, goal access and import snapshots.
[Elab_modules](../../agda-oxide/semantics/elab/driver/elab_modules.ml) keeps
recursive source checking, module loading and cycle detection together.

The two includes keep the original names and type identities. Removing
the includes and joining the three source blocks in dependency order
recovers the original 1,328 lines byte for byte. A consumer compiled
against the original inferred signature with the pinned release compiler.

The three safe Agda specifications retain all 23 definitions. They model
session transitions, updates to the module table and rejection of a
self-import. The executable tests retain the original 125 cases and
the interval differential case. Two new cases check the step charge
on repeated snapshot restoration and the exact failing path, diagnostic
and loader requests for a transitive cycle.

The [paired measurements](../bench/history/2026_12_15_elaboration_sessions/README.md)
compare imported scopes, all four evaluator modes and the CLI on
successful and rejected input.
