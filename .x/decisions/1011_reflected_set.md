# Preserve the primitive Set name in reflection

Cubical.Structures.Auto and Cubical.Tactics.Reflection both construct
a reflected type with `def (quote Type) ...`. Here `Type` is a renamed
import of `Agda.Primitive.Set`. The surface syntax of a sort had no
corresponding name literal in agx.

Agda 2.8.0 registers a `PrimitiveSort` with its successor sort as type
in `Rules/Builtin.hs` and reports a primitive definition in `Quote.hs`.
Allocate one such name per session. Use the same identity in the
implicit scope, explicit imports, renamed entries and forked sessions.
Retain the specialized surface representation for sort applications.

Route reflected applications of that name through the ordinary Set
rule. A reflected argument carries a checker alongside a placeholder
syntax tree. Run the checker on the supplied level so an ill-typed
argument cannot disappear behind a fresh hole. Keep the ordinary
arity, visibility and universe polymorphism checks.

Agda 2.8.0 showed the same qualified name for the bare, qualified and
renamed spellings. It double-checked the reflected bare and successor
levels and the `prim-fun` case of `getDefinition` in safe mode.
Other primitive sorts still lack reflected names.

[Package checks and controls](../bench/history/2026_12_13_reflected_set/README.md)
include the Nat solver examples.

The initial change left the HIR boundary at the end of the core's
reserved globals. This exposed the new primitive as a source definition
and shifted the kernel tests' numeric constructor guesses. Publish the
first source slot from the elaborator and check it against the store
after session setup. The original HIR snapshot and kernel proposals
now pass without changing the expected output.
