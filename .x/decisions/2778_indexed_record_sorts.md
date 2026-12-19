# 2778. Read the sorts of indexed record applications

Generalized variables in slices can have a projected object type.
A functor variable can quantify over two other records. Inspect the
readback of a checked application of two or three names, so the
qualified and opened forms of a field have the same head. Inspect
only the supported telescope shapes. Require in-scope variable
arguments and either a saturated defined record or a projection
from a variable. Check the inferred sort of the whole telescope.
Only the record case admits Setω. Normal declaration settlement and
checking of the variable at each use still apply.

Inspecting the written application alone lost an opened projection
in Cat.Solver. The native module regression caught that version.
Agda 2.8.0 and the checker agree on the slice and map witnesses and
reject paths with unrelated right endpoints under -Werror. See the
[package measurements](../bench/history/2026_12_19_cubical_mini_indexed_categories/README.md).
The overloaded inverse projection in Cat.Displayed.Morphism is open.
