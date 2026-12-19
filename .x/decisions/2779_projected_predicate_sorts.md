# 2779. Generalize a predicate over a projected domain

Pred Ob ℓ in the sliced construction reads back as a level binder
followed by a projected domain and a universe at the bound level.
Require the primitive level type, a projection from a variable and
exactly that level in the result. The resulting telescope can live
in Setω. Check its sort as for generalized record applications and
still finish all declaration obligations.

Agda 2.8.0 and the checker accept the predicate identity under
-Werror and reject returning its value at the object type. General
level expressions in this position remain outside this rule. See the
[slice controls](../bench/history/2026_12_19_cubical_mini_sliced/README.md).
