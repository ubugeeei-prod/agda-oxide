# Check erased locals where an inferred solution uses them

A run-time hole in the presence of an erased local `n` used to lose that
local before unification. This rejects a solution like `forget n` even
when `forget : @0 Nat → Nat`. In agda2hs the inferred endpoints of a
proof in `Haskell.Law.Num.Def` contain a negation with erased evidence.
Removing that evidence from scope blocked the entire equality chain.

Keep the original context for typed holes under erasure. These have an
obligation that checks the quantity of the solution, including local
variables, once its head is known. Check the arguments of an application
according to the function type. An erased argument may contain the local.
A run-time occurrence still prevents inference. An unresolved solution
still needs its quantity check. Preserve the stricter scope of untyped
metavariables and the separate check before index refinement.

In an isolated module with `infer : {x : Nat} → P x`, Agda 2.8.0 with
double checking and agx both infer `forget n` from the expected result
for `infer` and `infer {_}`. Both reject inferring either `n` or
`expose n` with `expose : Nat → Nat`. The upstream Issue5058b
still fails at 16:8. The native tests cover nested argument positions
and pin the 124, 76 and 28 definitions of Law.Num.Def, Integer and Nat.
The Word module requests `--allow-unsolved-metas` and remains unsupported.

See the [paired control](../bench/README.md#erased-locals-in-solutions).
