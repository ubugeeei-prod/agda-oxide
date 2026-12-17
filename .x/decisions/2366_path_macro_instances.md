# 2366. Give path macros their pending instances

The last step of `equivFrom1≡0` in CommAlgebra.Instances.Terminal
asks the ring solver to prove `1r · x ≡ x`. The right endpoint has
already determined the carrier. The left still uses pending instance
projections. Normalising the reflected type then fails on an unsolved
metavariable.

Before running a fully supplied macro on an expected path, give pending
instances one ordinary non-final pass. The existing resolver decides
which goals it can discharge. Do not default a level, discard an
obligation or retry the tactic. Keep the previous order during a
solution trial, operand capture or rewriting. This leaves the interpreter
and the checking of generated terms unchanged.

The new head operand test failed before this change. Agda 2.8.0 and the
four Ag2O modes accept the reduced case. Changing the target, omitting
the instance and selecting a point at the wrong numeral all fail in
both checkers. The first successful per-module budget is 10,066 in all
four modes. At 10,065 the Reflection dependency exhausts the budget.
The forced release core, elaboration and upstream fixture aliases passed
3,154 named cases. See [the package check and controls](../bench/history/2026_12_17_cubical_path_instances/README.md).

A path whose endpoints depend on another operand of a surrounding
function can still need that operand checked before reflection.
