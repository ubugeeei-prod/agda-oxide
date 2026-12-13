# Report obsolete constructor pragmas without binding again

Agda 2.8.0 still resolves the argument to `BUILTIN REFL`. After
resolution it emits `OldBuiltin`. The equality datatype already
determines reflexivity. The same rule covers `ZERO` and `SUC` for
naturals and `NIL` and `CONS` for lists. See the pinned
[checker](../fixtures/git/agda/src/full/Agda/TypeChecking/Rules/Builtin.hs#L892).

Resolve a global or constructor name at top level and use the ordinary
warning machinery. A missing name still fails. Do not register a new
binding, check for duplicates or override the datatype's constructor.
We still refuse bound contexts and aliases that this path cannot resolve.

Use one list of [declaring builtins](../fixtures/git/agda/src/full/Agda/Syntax/Builtin.hs#L485)
for the declaration inventory and the warning precheck. Only those
pragmas can raise `BuiltinDeclaresIdentifier`. This lets `-Werror`
reach the obsolete pragma and report its actual warning without
suppressing the guard for a declaration like `BUILTIN TYPE`.

[Package checks and differential cases](../bench/history/2026_12_14_old_builtins/README.md)
