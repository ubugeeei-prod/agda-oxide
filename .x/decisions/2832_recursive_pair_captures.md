# 2832. Follow recursive captures across both copattern fields

At SphereProduct line 350 two calls to the local cup product differ
in the outer natural numbers captured by both generated field helpers.
Their recursion goes through the pair. The second field also refers
to the first in its path type. Treating either edge as an observation
made the unused numbers relevant to conversion.

Extend [shared parameter analysis](1122_shared_copattern_parameters.md)
only while the visible owner and both helpers retain their checked
trees and have no rewrite rules. Start with the shared prefix. Inspect
both fields under the same assumption about unused slots, including
the result types at the shared arity. A recursive application supplying
that prefix can omit uses in those slots. Count all later arguments.
Remove any slot observed in either field and repeat. Only a fixed point
adds evidence. Fall back to the existing comparison after four rounds.

The [specification](../../agda-oxide/semantics/core/unify/unify_variance.agda)
checks a cycle through both fields. Executable cases include a path
whose type depends on the first field. A Boolean used by either field
still distinguishes the calls. Larger recursive groups remain open. See the
[control](../bench/history/2026_12_20_cubical_sphere_product/README.md).
