# Project matchable record patterns independently of eta

A nonrecursive record marked no-eta-equality and pattern can supply
local names through its projections. For a defined record outside the
inductive record set, use the same matching permission as clauses.
Check the constructor identity, irrelevance and field visibility as
before. Keep the original scrutinee in the dependent result type.
The record retains its original conversion rules.

In six reduced examples Agda 2.8.0 --double-check and all four modes
agreed. A lambda binder, projection equality on a neutral receiver,
a let binder and a clause all checked. Removing pattern failed, as did
claiming mk (get r) ≡ r by reflexivity. The original
Graded/Usage/Inversion.agda previously stopped on invUsageSuc at
405:8 and now checks 1,208 definitions.

## Specification

The colocated [Matchable module](../../agda-oxide/semantics/elab/expressions/binders.agda)
proves that binding an entry's dependent value computes to projection
on any receiver. Constructor reconstruction uses a separate proof by
cases. Agda 2.8.0 --safe --double-check and all four modes accepted the
49-definition file. Replacing the last clause with `reconstruct p = refl`
failed in all five checks on the receiver equality. This is a specification
proof. Refinement of the OxCaml implementation remains open.

## Cost

Use the [reference command](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
on Graded/Usage.agda with the pinned compiler and /usr/bin/time -lp.
All runs checked 1,053 definitions.

| Build | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| 47e5c1f4 | 2.05 | 406568960 | 17747273085 |
| Projection | 2.01 | 406110208 | 17760470062 |
| Projection | 1.99 | 405815296 | 17752123968 |
| 47e5c1f4 | 2.01 | 405520384 | 17747372927 |

Mean instructions increased by about 0.05%. These samples establish
no clear timing change.
