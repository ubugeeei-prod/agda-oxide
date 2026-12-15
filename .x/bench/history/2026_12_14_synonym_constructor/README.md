# Constructor choice in a synonym passed to a dependent function

Compare the native executables before and after
[decision 1236](../../../decisions/1236_synonym_constructor.md) on arm64
macOS with the pinned OxCaml toolchain. The binaries have the following
SHA-256 hashes.

| Sample key | Build | SHA-256 |
| --- | --- | --- |
| 822 | Before | `2d145c1bc0b43c1752dc5693dba45030f55414985ca4a3683ae8949204e74141` |
| 824 | After | `de1dcbe64a28028d48a72ed904750e6b948ccdfe46e82930473460419a679bc2` |

The [samples](samples.tsv) exercise a non-overloaded global in the same
dependent operand position. Use the prefix of the `cong` case in
[synonym_terms_test.ml](../../../../agda-oxide/semantics/elab/notations/synonym_terms_test.ml)
with module name `control` in `control.agda`. Append this definition once.

```agda
f : Bool → Bool
f x = x
```

Append the following pair 1,200 times with `N` replaced by the decimal
integers 0 through 1199.

```agda
cN : (x y : Bool) → x ≡ y → f x ≡ f y
cN x y p = cong f p
```

Run each sample in a separate process with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact control.agda`.
All checked 1,205 definitions with identical stdout. Agda 2.8.0 also
accepted the control with `--no-libraries --double-check -i .`.

| Median of five runs | Before | After |
| --- | ---: | ---: |
| Elapsed seconds | 0.05 | 0.05 |
| User seconds | 0.04 | 0.04 |
| Peak RSS bytes | 27,017,216 | 27,066,368 |
| Retired instructions | 557,046,469 | 557,096,006 |

The median instruction count rose by 0.009% and peak RSS by 48 KiB.
Elapsed time was unchanged at the resolution of the timer.

On eight short inputs the four Ag2O evaluation modes agreed with Agda
2.8.0 with double checking. The tests cover both constructor owners, a
mismatched endpoint, the wrong element type and a missing result type.
Three variants use a local synonym, a parenthesized synonym and a clause
pattern with the synonym's name. The first two pass and the last one
fails. All four positive cases were previously rejected.

The original graded-type-theory file `Definition/Untyped/Properties.agda`
at `fbe73619ae020bee2ca5caabf97903d1eef5df7d` advanced from line 147 to
a separate inference failure at line 1386. This probe contributes no
additional checked module.
