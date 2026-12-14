# Reject a declaration that shadows a visible module

The [Presheaf.More check](../bench/history/2026_12_14_project_dependencies/README.md)
used to finish despite the duplicate `PresheafNotation`. In the selected
Cubical revision `Presheaf.Base` already exports that module. The open
import makes the name visible before the section on line 55 begins.
Agda 2.8.0 reports `ShadowedModule` there, even without a later use.

Follow Agda's [checkForModuleClash and NewModuleName](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Translation/ConcreteToAbstract.hs#L683-L698).
Check the current module namespace before entering a named section or
checking an alias. Reject qualified local declarations as well. A file
header can still be qualified. A datatype or record introduces its
module when the body appears, so a separate signature can precede the
definition. An ordinary term of the same spelling occupies a different
namespace. A private declaration still needs a fresh module name.

A qualified import such as `import Pkg.File` alone creates no named
module `Pkg`. Use the module identity to distinguish that case. Install
a new section or alias with the existing import overlay so that qualified
lookups can still reach `Pkg.File`. Opening the new `Pkg` must not open
or export the independently imported branch. Keep the existing rules
for opening modules, including multiple paths to the same binding and
names that become ambiguous only after opening two modules.

Give the built-in `Agda.Primitive` its own identity. A `using` list
retains the identity and telescope of the original module, even when
it selects no exports. An explicit alias therefore reserves its name
with or without the implicit sort import.

[Measurements and oracle comparisons](../bench/history/2026_12_14_module_clash/README.md)
cover the namespace distinction. The rejected project file remains
outside the compatibility inventory.

The [second constructor block](../fixtures/owned/features/ch11_mutualrecursion/ex10_reject_second_constructors_block.agda)
already has a completed datatype and its constructor namespace. Agda 2.8.0
reports a duplicate definition of Colour on line 14. Ag2O now reports
the duplicate module there, replacing the misleading missing signature
message. The case still rejects. Replaying all 1,067 owned feature cases
changed only this diagnostic.
