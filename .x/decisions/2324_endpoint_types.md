# 2324. Leave an open carrier unsolved by a stuck endpoint type

[ZCohomology.GroupStructure line 278](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/ZCohomology/GroupStructure.agda#L278)
declares `help : (λ i → ∣ loop i ∣ₕ +ₖ (-ₖ ∣ loop i ∣ₕ)) ≡ refl`.
The carrier of the path is open, as are the truncation levels `?n i` of
`∣_∣ₕ`. When the signature was settled, the obligation for the endpoint
`∣ base ∣ₕ` of `refl` compared its type `∥ S¹ ∥ (?n i0)` with the open
carrier and solved the carrier with it. The body later fixes the carrier to
`coHomK 1`. That leaves `∥ S¹ ∥ (?n i0) = HubAndSpoke S¹ 2`, which inverting
`∥_∥_` cannot solve because `?n i0` is no pattern, and
`?n i = ?n i0`, which no pattern unification solves either.

Agda does not compare the type of an assigned solution. Its trace keeps
`coHomK (?n i) =< ?A` postponed until the body solves `?A`, then inverts the
constructor-headed `coHomK` and `∥_∥_` at the pattern `?n i`. The checker keeps
its obligation, but `Metas_solutions.conform` now waits when the expected
type is an unsolved metavariable and the solution's type is stuck on another
one. The obligation is retried as metavariables are solved and checked
against the final assignment. Nothing is accepted without that check.

## Evidence

Agda 2.8.0 with `--no-default-libraries` and the checker agree on the
source cases in
[`metas_endpoint_types_test.ml`](../../agda-oxide/semantics/elab/constraints/metas_endpoint_types_test.ml).
Both accept endpoint types fixed by the body to `Hub S¹ 1` or `Trunc S¹ 2`
and reject the carriers `Hub Nat 1` and `Nat`. The previous build rejected
both accepted cases with the unsolved implicit argument.

[`metas_solutions.agda`](../../agda-oxide/semantics/elab/constraints/metas_solutions.agda)
proves a property of a model, not of the implementation: moving an
obligation to the end of the list does not change the conjunction of the
verdicts.

ZCohomology.GroupStructure now checks its 215 definitions at the default
budget; the build without this change still fails at 278:17. All 909
modules of the
[latest coverage list](../bench/history/2026_12_16_cubical_row_transformations/checked.txt)
still check. The universe walls of CommRing.Properties line 363 are
[2309](2309_universe_walls.md).
