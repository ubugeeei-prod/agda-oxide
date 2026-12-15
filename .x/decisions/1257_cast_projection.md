# 1257. Project the fixed field of a cast

In [Cubical.Experiments.HoTT-UF](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Experiments/HoTT-UF.agda#L93),
function extensionality changes the proof in a dependent pair.
The first projection should still compute to five. The endpoints
are distinct functions, outside the [closed loop rule](1071_index_transport.md).

## Observe only the first field

Agda 2.8.0 prints the following shape for the generated constructor
clause of the cast `move` with `-v tc.cover.trxcon:20`. Here `k`
is the corrected index line, `x` its starting point.

```agda
primTransp (λ i → P (k i)) φ (move P refl (primTransp (λ i → P x) φ u))
```

The inner transport can change the input even when its type is
constant. Require that projection commutes with both transports and
selects a type with identity transport. In that case the corrected
line is immaterial to this one field. Keep the whole cast blocked.

[Eval.project_identity_cast](../../agda-oxide/semantics/core/eval/eval.ml)
requires a rigidly blocked cast and transported reflexivity at zero.
Check that the registered transport has the same Kan primitives as
homogeneous composition. Reuse the homogeneous identity telescope and
the first split check. Demand the exact result `P x → P y` and the
branch returning its argument. The level, carrier and left endpoint
must be independent of the interval. Inspect the motive at a fresh
variable. It must yield a saturated eta record whose first projection
selects a direct type parameter. Resolve the declared slot against
the reversed spine and require a defined, visible, parameterless,
unindexed datatype in Set. A higher inductive type can qualify, even
when the value is neutral.

Leave rewriting and operand capture alone. Bound the prefix and
record parameters separately at 32. Use the existing charged opening,
occurrence and case tree traversals and enter a depth frame before
projecting recursively.

[IdentityCastProjection](../../agda-oxide/semantics/core/eval/eval.agda)
proves the two moves reduce to the original field given a direct
projection law and identity field transport. Deriving those premises
from checked metadata in the implementation remains open. More
general dependent projections still need the corrected index.

[Agda comparisons, limits and timings](../bench/history/2026_12_14_cast_projection/README.md)
