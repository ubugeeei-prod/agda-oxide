# PLFA Equality

[All 2,986 checked paths](current.txt) · [Decision 1272](../../../decisions/1272_small_equality.md) · [Addition](additions.txt) · [Differential cases](cases.tsv) · [Samples](samples.tsv)

[PLFA](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
advances from 16 to **17 of 26** original files over the
[previous inventory](../2026_12_14_project_dependencies/current.txt).
The earlier checker stopped at 455:27 in Equality. The changed checker
checked all 52 definitions without diagnostics in reference, cached,
native and projection modes using the default budgets.

Set `P=.x/fixtures/git/plfa/src`, `S=.x/fixtures/git/standard_library/src`
and `FILE=plfa/part1/Equality.lagda.md`. Run
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$P" --include "$S" "$P/$FILE"`.
Agda 2.8.0 checked a byte-identical copy of the file and the pinned
`Level.agda` from the standard library using
`agda --no-libraries --double-check -i . "$FILE"`.

## Additional projects

The 47 additional projects now cover at least 2,986 of 9,424 paths
(31.69%) across the [same three dependency versions](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
PLFA uses the standard library. Its new file adds one to each column
of the previous comparison, bringing the totals to 2,933 with Cubical
v0.9, 2,936 with 2d159b4d and 2,984 with f92da774. Each path counts
only once in the union.

## Reduced examples

In the table replace each literal `\n` in the source column with a line
break and append a final newline. Compare
`agda --no-libraries --double-check -i . TARGET` and
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE TARGET`.
All four modes returned identical output on each input. Six previously
rejected modules passed, including reduction by reflexivity. All ten
negative cases stayed rejected, including the stuck reflexive split
under `--without-K`, a wrong proof, an unresolved hole, a nondecreasing
loop and a large carrier for a named equation. Agda also accepts higher,
wide and polyPrimitive. These three are still unsupported. The table
compares exit codes rather than warning text.

## Equal-output control

Build both variants with OxCaml 5.4.0+ox on Apple M2 Max with the same
dependencies from `29079cd7` and the concurrent JIT change for decision
1275. Only the implementations of `abstraction.ml` and `auxiliary.ml`
differ. Use `-O3 -opaque -zero-alloc-check all` and the
[allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Start `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Equality using (_≡_; refl)
data B : Set where
  t f : B
```

Append the following pair for each suffix `N` from 0 through 159.

```agda
trN : (x y : B) → x ≡ y → x ≡ y
trN x y p rewrite p = refl
```

Agda 2.8.0 double checked the explicit import above. The before and
after builds both checked all 323 definitions. The original timing input
omitted the `using` clause. The two hashes below distinguish these inputs.
Warm up each binary once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Every process printed 323 definitions eight times
with identical output.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.14 | 0.14 |
| User seconds | 0.07 | 0.07 |
| Allocated bytes | 114,416,480 | 114,416,480 |
| Peak RSS bytes | 22,904,832 | 23,085,056 |
| Retired instructions | 1,267,870,565 | 1,268,666,593 |

Median elapsed time and allocation were unchanged. Peak RSS rose
180,224 bytes and instructions rose by 0.06%.

| Input | SHA-256 |
| --- | --- |
| Equality chapter | `12e0d1c9c62550296e7ca6e633f1a9f2ebd3572830deac9f5799164e416305a9` |
| Explicit import | `03b87ac2294353e70ef684a654d2f50caed367f60b59c73d405f875f64c2fd3a` |
| Timed control | `a0baa03f56ed63c700d1e19f4fef4a4145d6a7b6489f183e19dedd79e8099bad` |
| Paired baseline | `446cf17586ca1005e489128fa0ff322a4ee6f3a8e84c24f13079d175536cbed0` |
| Paired change | `fd22a6616811582079d9fe1d6fb1bbf10923636894ac675075814b1d87b64534` |
| Differential baseline | `7452d882b07b54bb7a313cd6d8a69bb64c52324460bf9e3e3ad22c8204eb2aaa` |
| Differential candidate | `e6eef001f2c0c38b19d898891d3a7f41d89be7304e101097e7bad66059fb2ec6` |
