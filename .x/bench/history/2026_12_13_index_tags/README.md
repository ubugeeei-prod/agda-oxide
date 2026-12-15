# Reading tags after transport

[720 preceding files](../2026_12_13_free_categories/README.md)
and the two files below give at least 722 of 1,257 (57.44%)
on Cubical f92da774. Agda 2.8.0 and all four Ag2O modes checked
each original with the library options. Use
`ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.

| Path | Definitions |
| --- | ---: |
| Cubical/Relation/Binary/Order/QuosetReasoning.agda | 67 |
| Cubical/Data/Nat/Logarithm.agda | 88 |

Previously the implicit proof at line 150 of QuosetReasoning
was unresolved. Data.Nat.Root still exhausts the literal range.

## Unknown source

Measure the [observation rule](../../../decisions/1126_observed_index_tags.md)
on a source whose tag remains unknown. Start with the declarations
through `move` in the [constructor tag test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml).
Add the following inside the parameterized module and repeat the
test with suffixes 0 through 255.

```agda
  refl : {b : Bool} → b ≡ b
  refl {b} i = b
  test : (x y : A) (p : x ≡ y) (r : R x y) → tag (wrap (move x y p r) true) ≡ tag (wrap (move x y p r) true)
  test x y p r = refl
```

Use `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Demo.agda`
on Apple Silicon with the pinned compiler. Warm both builds and
alternate order for eight pairs. Each returned identical output for
263 definitions. The [first trial](eager.csv) raised instructions by
8.4% over b5aefa03. Looking for the source point first reduced the
increase to 1.5% in the [second comparison](pairs.csv). Wall time
was unchanged at the median. Other checks ran concurrently.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| b5aefa03 | 0.04 | 0.025 | 22,298,624 | 315,312,307 |
| Source first | 0.04 | 0.03 | 22,298,624 | 320,070,102.5 |
