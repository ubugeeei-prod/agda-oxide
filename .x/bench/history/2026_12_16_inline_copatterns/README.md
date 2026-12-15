# Inline non-eta records

[Decision 2130](../../../decisions/2130_inline_copatterns.md)

## Validation

Run `check --jobs 1 --diagnostics compact --eval-mode MODE --include ROOT FILE`
on pinned Agda's `test/Succeed` with that directory as ROOT.
Reference, cached, native and projection accepted `IApplyRecConstrInline`
with 16 definitions including the two new private field functions,
and `NestedRecConstrInline` with 15. Agda 2.8.0 with
`--no-libraries --double-check` accepted the former.

The reduced example uses a family projected from an object, with
one variable field and one numeric literal. Agda and all four modes
accepted reflexivity after projecting both fields. They rejected
reflexivity against the whole constructor, a mistyped field and the
translation under `--exact-split -Werror`. A second record packages a
type with an element of that type. They accepted its dependent item
projection and rejected the same whole-constructor equality.

## Work and memory

Compare the parent of the translation change (A) with the translation
(B) in fresh processes using reference mode and `/usr/bin/time -lp`.
The first two inputs produced byte-identical stdout in all A and B
runs. The last input required the new translation and is recorded
only for B. Both repeated workloads passed Agda double checking and
reported 1,204 definitions on B.

For each repeated workload use this header.

```agda
open import Agda.Builtin.Nat using (Nat)
record R : Set where
  no-eta-equality
  field x y : Nat
{-# INLINE R.constructor #-}
```

Append the following definitions with suffixes from 0 through 399
for the explicit projections.

```agda
pair0 : Nat → R
pair0 n .R.x = n
pair0 n .R.y = 2
```

For the translation workload keep each signature and use
`pair0 n = record { x = n ; y = 2 }` with the same suffixes.

| Input | Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| NestedRecConstrInline | A | 0.01 | 0.00 | 12058624 | 64141210 |
| NestedRecConstrInline | B | 0.00 | 0.00 | 12025856 | 63539708 |
| NestedRecConstrInline | B | 0.00 | 0.00 | 12025856 | 63593495 |
| NestedRecConstrInline | A | 0.00 | 0.00 | 12058624 | 63540226 |
| Explicit | A | 0.01 | 0.01 | 21233664 | 119245951 |
| Explicit | B | 0.01 | 0.01 | 21151744 | 119264324 |
| Explicit | B | 0.01 | 0.01 | 21151744 | 119005174 |
| Explicit | A | 0.01 | 0.01 | 21233664 | 118948447 |
| Translation | B | 0.01 | 0.01 | 21200896 | 120451374 |
| Translation | B | 0.01 | 0.01 | 21200896 | 120436587 |
| Translation | B | 0.01 | 0.01 | 21200896 | 120488949 |
| Translation | B | 0.01 | 0.01 | 21200896 | 120669643 |

Elapsed times are too short for a speed claim. On B the translation
input used 49,152 more peak bytes than the explicit input and about
1% more instructions, including the cost of parsing different source.
