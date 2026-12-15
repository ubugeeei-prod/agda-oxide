# Declaration keyword dispatch

[Decision 1730](../../../decisions/1730_declaration_keywords.md) describes
the grammar split. Compare 51eda6bee and the revised `Parse.parse` in
one native process on an Apple M5 Pro, OxCaml 5.4.0-ox9, `-O3 -opaque`.
Both parsers use the same lexer, cursor, grammar and scanned tokens.
Check physical token ownership, preambles, headers and declaration trees
before timing. The separate diagnostic and budget comparisons include
malformed input. All 43,463 comparisons also agreed on allocated bytes.

## Repeated inputs

Warm both parsers with eight calls. Start each of seven trials with a
major collection, then alternate the order over 20 batches of eight calls.
The pairs give CPU milliseconds before/after. Report the median of the
seven paired percentage changes. Measure allocated bytes per call
separately over 40 calls after a major collection and round to bytes.

| Input | Work per parse | Bytes before | Bytes after |
| --- | --- | ---: | ---: |
| plain | 300 applications of `f g x` | 242,602 | 242,602 |
| lambda | 300 nested typed and untyped lambdas | 509,002 | 509,002 |
| atom | 300 record expressions with named arguments and idiom brackets | 576,202 | 576,202 |
| block | 300 two-statement `do` blocks | 414,202 | 414,202 |
| markup | 300 elements with an attribute, a splice and a child | 368,706 | 368,706 |
| notation | 150 pattern synonyms paired with 150 syntax declarations | 161,602 | 161,602 |
| where | 300 one-clause `λ where` expressions | 183,802 | 183,802 |
| postulate | 300 postulate blocks with one signature | 161,002 | 161,002 |
| open | 300 `open import A` declarations under `module M where` | 64,002 | 64,002 |
| mutual | 300 mutual blocks with a clause | 139,402 | 139,402 |
| fixity | 300 `infixl 4 _+_` declarations | 51,802 | 51,802 |
| record | 300 records with a constructor and a field | 332,602 | 332,602 |
| interleaved | 300 interleaved mutual blocks with `data _ where` and one constructor | 216,202 | 216,202 |
| data | 300 ordinary datatype declarations with one constructor | 273,802 | 273,802 |
| directive | 300 `no-eta-equality` directives | 27,802 | 27,802 |
| real | Pinned standard library `Data/List/Base.agda` | 424,842 | 424,842 |

| Input | Change | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| plain | -0.90% | 30.642/30.418 | 31.957/31.533 | 31.482/31.078 | 30.555/30.586 | 29.060/28.799 | 30.628/30.900 | 31.348/30.898 |
| lambda | +0.52% | 53.783/54.060 | 53.483/53.992 | 53.551/53.425 | 53.881/54.631 | 53.623/54.037 | 53.704/53.545 | 54.652/54.736 |
| atom | +0.39% | 84.256/84.530 | 88.715/89.713 | 88.481/88.491 | 84.637/85.277 | 88.794/89.673 | 83.728/84.055 | 86.058/86.362 |
| block | -0.11% | 55.361/54.493 | 54.042/54.494 | 56.336/56.700 | 56.346/55.180 | 56.194/56.100 | 54.722/55.840 | 55.215/55.155 |
| markup | +0.26% | 48.244/47.854 | 49.020/49.745 | 50.233/49.683 | 48.920/48.540 | 48.204/48.373 | 49.430/49.560 | 48.359/48.995 |
| notation | -31.53% | 32.388/22.444 | 32.180/21.962 | 32.013/21.869 | 32.303/22.407 | 31.930/21.753 | 31.370/21.857 | 31.433/21.521 |
| where | +0.53% | 26.521/26.661 | 26.540/26.392 | 27.330/28.031 | 28.973/28.617 | 27.232/27.191 | 26.625/26.827 | 26.802/27.459 |
| postulate | -6.91% | 21.488/20.400 | 21.475/19.992 | 21.529/20.205 | 21.470/20.431 | 21.320/19.816 | 21.421/19.797 | 21.872/20.313 |
| open | -0.99% | 10.940/10.791 | 10.714/10.640 | 11.049/10.760 | 11.253/10.959 | 10.605/10.731 | 10.886/10.893 | 10.792/10.685 |
| mutual | -20.58% | 28.610/21.799 | 28.060/22.569 | 28.635/22.137 | 28.177/22.379 | 28.082/22.411 | 27.422/22.016 | 28.097/21.791 |
| fixity | -24.65% | 10.569/7.959 | 10.499/7.875 | 10.535/7.892 | 10.925/8.283 | 10.800/8.203 | 11.020/8.456 | 10.660/8.032 |
| record | -19.14% | 58.599/46.948 | 58.144/47.260 | 58.476/47.866 | 58.297/47.340 | 57.548/46.441 | 58.132/46.526 | 57.763/46.709 |
| interleaved | -11.39% | 32.503/28.427 | 32.076/29.027 | 31.594/27.996 | 32.122/28.243 | 32.764/28.512 | 32.487/29.000 | 30.482/27.180 |
| data | -0.70% | 30.798/30.347 | 30.340/30.379 | 34.318/34.136 | 33.261/32.957 | 30.916/30.699 | 31.026/31.088 | 33.652/33.050 |
| directive | -64.15% | 12.285/4.406 | 11.769/4.550 | 12.497/4.561 | 12.401/4.446 | 12.337/4.375 | 12.377/4.335 | 12.507/4.378 |
| real | -0.28% | 60.833/60.661 | 62.393/61.806 | 60.032/60.539 | 60.597/58.703 | 54.836/55.207 | 61.872/60.632 | 57.170/57.880 |

The largest increase was 0.53% for `λ where`. The keyword-heavy samples
ranged from a 0.70% reduction on ordinary data declarations to 64.15%
on record directives. The latter previously tried nearly all keywords.

## Corpus measurements

Stream the files in path order and scan once per file. Warm both parsers
once and alternate the order by file and trial. Accumulate CPU time for
one parse per file per trial, including error and limit outcomes. The
owned sample totals less than ten milliseconds per trial, so repeat it
with 32 calls per timed batch. The two runs disagree on the direction
of that small change.

| Sample | Paired median change | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| owned | +0.99% | 9.010/9.099 | 8.492/8.462 | 8.632/8.737 | 8.703/8.504 | 8.533/8.622 | 8.474/8.503 | 8.477/8.720 |
| pinned | -0.37% | 264.746/264.632 | 266.495/261.328 | 264.507/265.282 | 263.206/262.243 | 260.325/262.587 | 265.786/261.098 | 261.700/260.162 |
| owned32 | -0.91% | 260.597/258.187 | 253.177/251.667 | 251.518/249.548 | 250.818/248.530 | 249.503/247.349 | 249.808/246.339 | 249.751/246.862 |

Both owned rows use 1,400 repository fixtures. The pinned set has 3,646
upstream Agda inputs, 1,187 standard library files and 470 graded library
files. All files also passed the byte comparison.

## Exploratory variants

Routing every keyword through a local string increased paired median CPU
time on ordinary data declarations by 3.00%. A separate static lookup
over borrowed slices using `Static_map.find_slice` increased it by 0.90%.
On the directive sample these trials reduced time by 61.62% and 61.74%.
Both passed the allocation and budget comparisons. The table adds startup
work outside these timings. Keeping the context-sensitive `data` branch
at its caller and inlining the local spelling helper gave the final match
above without a new dependency.
