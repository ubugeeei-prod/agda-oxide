# 1208. Stop instance marking at module boundaries

[Agda 2.8.0's mkInstance](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Concrete/Definitions.hs#L1276-L1318)
leaves modules alone. A module inside an instance block starts its own
declaration scope. Save and clear the enclosing instance marker while
checking the telescope and body, then restore it even on failure.
An inner instance block can mark its own signatures. The normal module
checker still enforces scope, export rules and body checking. Admit
private blocks containing only modules here. Keep the existing local
instance restrictions.

An inferred definition also supplies a type to subsequent declarations.
Register it when that type is known, like a written signature. This lets
`Default-ℤ` use `Default-ℕ` before the block ends. Use the existing
nesting check to exclude where helpers and the declared-ID list to avoid
registering a candidate twice.

Agda 2.8.0 with `--safe --double-check` and all four Ag2O evaluators
check the laws in `declarations.agda` for parameterized nested instances
and earlier siblings. Differential controls reject leaked plain and
inferred names, a forward instance reference, an ill-typed module body
and an attempt to use a private module from outside its owner. Native
declaration, definition, instance and warning tests exercise the checker.
See [paired timings](../bench/history/2026_12_14_instance_modules/README.md).

With pinned imports and default budgets, Ag2O checks
`Class.Default.Instances` (26 definitions), `Class.Semigroup.Instances`
(51), both public re-exports and `Class.Applicative.Instances` (35) in
[standard-library-classes](https://github.com/agda/agda-stdlib-classes/tree/a21d7b5ed8326cbe2f10ac13bd3c6cbee12d2caf).
Downstream [standard-library-meta](https://github.com/agda/agda-stdlib-meta/tree/e0a5dd0fb46df9d056b1fe1296afec14e222a8ff)
checks `Class.MonadError` (28) and `Class.MonadReader` (31).
`Tactic.Eta` still exhausts the normal budget. A diagnostic run with
`--max-steps 2000000000` reaches an unresolved recursive local `go` in
`Class.Traversable.Instances` at 22:22. No limits changed.
