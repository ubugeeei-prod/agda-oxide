# 1218. Restrict ordinary codomains to the scope of a generalized family

## Problem

In `Equality.agda` at `efb85fca`, the signature of `cong-canonical`
passes a generalized function `f : (x : A) → P x` to a congruence
operation expecting `A → B`. There are extra binders Δ in scope when
the codomain is inferred. This gives the pattern equation
`?P Γ x = ?B Γ Δ`. Each side mentions variables unavailable to the
other, so direct assignment can fail in both directions. Waiting until
the family freezes leaves a spurious `P !=< P` at 630:26.

## Rule

After both assignment attempts fail, restrict the ordinary hole to the
variables shared by the two spines, in its original argument order. A
solution of this pattern equation cannot depend on any variable absent
from the other spine. Keep the original equation for retry. The family
can now acquire a constant codomain before generalization, with the
level and scope obligations of [1096](1096_inherited_sort.md).

Require one writable kept meta and one writable ordinary meta. Both
spines must consist of distinct plain variables. Skip this step during
operand capture or rewriting. Reuse the existing scope protection in
`narrow` and the budgeted argument and membership scans. Do not infer
independence from repeated variables or projected arguments.

## Verification and limits

The core regression checks both orientations, two kept metas, a frozen
family, repeated variables and a protected scope. The adjacent Agda
example passes Agda 2.8.0 with `--double-check`. Standalone controls
agree with Agda in reference, cached, native and projection modes. One
or three intervening binders work. Unconstrained dependent endpoints, an
escaping type or level and an unjustified reflexivity proof fail.

The first 634 lines of the pinned file with only its module name
adjusted check with Agda and in all four processor modes (288
definitions). The complete file now stops at 864:5 on the opaque
`cong₂-∘ʳ` signature. That case involves non-pattern arguments and
needs separate analysis. No full module gain is counted.

See [paired measurements](../bench/history/2026_12_14_family_scope/README.md).
