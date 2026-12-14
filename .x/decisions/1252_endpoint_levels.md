# 1252. Remove a cyclic level dependency before generalizing endpoints

## Failure

In the pinned `equality` project at `efb85fca`, `sym-subst` at
`Equality.agda:948` uses the motive `λ z → x ≡ z → z ≡ x`.
The generalized proof supplies a hidden endpoint `y : A`. Inference
can solve the sort of `A` to `Set (?ℓ Γ y)` using a level hole
introduced under the lambda. The generalized telescope must then place
`y` before `A` and `A` before `y`.

## Decision

Use the pending equation `?ℓ Γ z = ?ℓ Γ y` as evidence of independence
from `z`. The rigid variable `z` is local to the lambda while the kept
endpoint `y` already lives in Γ. The same head with identical outer
arguments must agree for every `z`. Reuse `open_level` to restrict that
level to Γ and retry the original constraints before ordering the
telescope. This retains the original level obligation and permits
universe polymorphism.

Require the actual cycle through the kept types of `y` and `A`. Restrict
only a writable ordinary level created for this signature, under one
extra binder with the full original context. Preserved scopes, guarded
equations, rewriting and operand capture are excluded. Written
variables must still represent distinct outer variables. A dependency
can be solved to a written endpoint, but identifying two written
endpoints would silently weaken the declaration. Keep the ordinary
cycle diagnostic when these conditions fail. The scans use the existing
step budget and create no persistent cache.

## Evidence and limits

The adjacent Agda specification passes Agda 2.8.0 with `--double-check`.
Native generalization tests include a valid proof, a wrong proof,
distinct written endpoints and a proof requiring K. All 33 named cases
and the differential case covering 1,500 generated declarations passed
in the isolated build. The [paired checks](../bench/history/2026_12_14_endpoint_levels/README.md)
include 175 substitutions in the motive.

The full file reaches line 1047, where an application of `cong` still
fails. It contributes no completed module. A separate monomorphic
variant of the wrong-endpoint case was already accepted incorrectly
and remains so. It has no level cycle. Fixing identification of written
variables in general needs a separate check of generalization order
and hidden arguments.
