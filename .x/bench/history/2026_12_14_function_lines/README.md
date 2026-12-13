# Cubical coverage at ef587a0e

All [745 listed modules](checked.txt) of
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
passed with their imports. This is a lower bound of 59.27% of 1,257.
The [previous 742](../2026_12_14_path_fields/README.md) all passed again.
Agda 2.8.0 with the library flags and Ag2O each checked the three
new sources individually.

| Original source | Definitions | Change |
| --- | ---: | --- |
| Cubical/Data/Nat/Lower.agda | 84 | [Function lines](../../../decisions/1139_function_lines.md) |
| Cubical/Algebra/Monoid/Submonoid.agda | 28 | [Operation laws](../../../decisions/1140_operation_laws.md) |
| Cubical/HITs/James/Inductive/Coherence.agda | 51 | [Square domains](../../../decisions/1141_square_domains.md) |

Use `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/PATH`.
The replay used 43 individual sources and 22 modules importing groups
of sources, in seven parallel processes. We counted each original path
once across 770 entries. Neither the importers nor modified controls
count. The first two sources also passed together and the third
individually in reference, cached, native and projection modes.
All 139 project specifications and proofs gave identical output in
those four modes. The standard library replay also passed all 1,187
modules, with unchanged output and warnings.

## Cubical v0.9

The [full run](results.json) with
`./x corpus --fixture cubical --jobs 5 --output .tools/pinned584`
checked the original b150186d checkout. Coherence now passes in
all four modes. The [individual outcomes](cubical.json) show 172
successes, 919 rejections and zero incomplete checks. Every rejection
first reaches `Cubical/Foundations/Equiv/Properties.agda:195:74`.

Agda 2.8.0 accepts this module under ordinary library flags. Adding
`--double-check` only to a renamed copy fails with `UnequalTerms`.
Changing the corner from `f x` to `f (s .fst (f x))` suffices for
that check. Ag2O also accepts all 71 definitions with this one
correction. See the [endpoint comparison](../../../decisions/0705_square_endpoint_oracle.md).
This experiment cannot predict how many dependents would pass.

## Quotation cost

Take the first 99 lines of upstream Cubical/Algebra/Group/GroupPath.agda,
rename the module to GroupProbe569 and add the five library flags to
its existing OPTIONS pragma. Warm both builds, then alternate which
build runs first over [eight pairs](pairs.csv) on Apple Silicon with
the pinned compiler. Other checks ran concurrently. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT GroupProbe569.agda`.
All outputs agreed on 84 definitions. The complete GroupPath still
exhausts the default budget.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 89982a7e | 5.845 | 5.695 | 798,957,568 | 60,117,086,542.5 |
| With [lambda reuse](../../../decisions/1138_lambda_wrappers.md), function lines and operation laws | 4.86 | 4.75 | 516,030,464 | 50,363,755,638.5 |

The combined build reduced retired instructions by 16.2% and peak RSS
by 35.4%. These measurements precede the final solver guard ordering,
argument accounting and square change.

## Successful inference controls

Run the same command in reference mode with a warm-up and eight
alternating pairs for each input. These comparisons use complete
builds and do not establish an isolated timing win.

* [Function samples](function_pairs.csv) compare 89982a7e (test564)
  with lambda reuse and function lines (test579). Rename Lower to
  lower_explicit, add the library flags and replace the final hole on
  line 252 with `(lemma (m .fst) (n .fst) (m .snd) (n .snd) (pathToIso P))`.
  Both check 84 definitions. Median user time changed from 0.38 to
  0.37 s, RSS increased by 24 KiB and instructions rose 0.01%.
  Unedited Data.Nat.Properties took 0.15 s on both builds.
* [Square samples](square_pairs.csv) compare the changed build above
  (test580) with ef587a0e (test584). Rename Coherence to Typed and
  make the binders of `coh-helper-cong` explicit in the signature as
  below. Both builds check the same 51 definitions. Median user time
  on v0.9 increased from 0.10 to 0.11 s. On f92da774 it stayed at
  0.11 s and RSS rose by 56 KiB. Instructions differed by less than
  0.02% on each version.

```agda
    {b c : A} {a' b' c' : B}
    {pa : f a ≡ a'} {pb : f b ≡ b'} {pc : f c ≡ c'}
    (p : a ≡ b) (q r : b ≡ c)
    {p' : a' ≡ b'} {q' r' : b' ≡ c'}
    {h   : PathP (λ i → pa i ≡ pb i) (cong f p) p'}
    {h'  : PathP (λ i → pb i ≡ pc i) (cong f q) q'}
    {h'' : PathP (λ i → pb i ≡ pc i) (cong f r) r'}
    (sqr : PathP (λ i → p i ≡ q i) p r)
    {sqr' : PathP (λ i → p' i ≡ q' i) p' r'}
```
