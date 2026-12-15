# Named non-eta record constructors

[Decision 2132](../../../decisions/2132_named_inline_records.md)

## Validation

Check Kitcat's original `src/Core/Trait/Effect.lagda.md` with
`check --jobs 1 --diagnostics compact --eval-mode MODE --include src`
and its package flags. The baseline stopped at line 29 on an undecided
UselessPragma. Reference, cached, native and projection each reported
five definitions after the change. Agda 2.8.0
`--no-default-libraries --double-check` accepted a copy of the module
with its original library file and `Core.Type`.

The four modes and Agda agreed on six small controls. Passing a
constructor as an argument and clearing its mark through either name
succeeded. Returning it directly under exact splitting and fatal
warnings raised InlineNoExactSplit. Marking a data constructor or a
non-eta pattern-enabled record raised UselessPragma. For the pattern
control the options disabled DuplicateRecordDirective and
UselessPatternDeclarationForRecord to isolate pragma eligibility.

## Measurements

Use reference mode in fresh processes with `/usr/bin/time -lp` for
f7862fd4 (A) and the changed pragma checker (B). Both produced
byte-identical stdout on Kitcat's `Core/Data/Sigma/Type.lagda.md`
(six definitions) and a repeated higher-order application (403).
The latter also passed Agda double checking. Use this header and
repeat the signature and equation with suffixes 0 through 399.

```agda
record R : Set₁ where
  no-eta-equality
  constructor mk
  field val : Set
{-# INLINE mk #-}
apply0 : Set → (R → Set) → Set
apply0 A k = k (mk A)
```

| Input | Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Sigma | A | 0.01 | 0.00 | 12435456 | 55797879 |
| Sigma | B | 0.01 | 0.00 | 12468224 | 54422721 |
| Sigma | B | 0.01 | 0.00 | 12402688 | 54870756 |
| Sigma | A | 0.01 | 0.00 | 12386304 | 54533309 |
| Repeated | A | 0.02 | 0.01 | 20840448 | 107065785 |
| Repeated | B | 0.02 | 0.01 | 20938752 | 106925547 |
| Repeated | B | 0.02 | 0.01 | 20889600 | 106699441 |
| Repeated | A | 0.02 | 0.01 | 20840448 | 106627353 |

Median peak memory increased by 24,576 bytes for Sigma and 73,728
bytes for the repeated input. Timings agree at the displayed precision.
