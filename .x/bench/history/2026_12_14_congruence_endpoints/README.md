# Keep congruence endpoints during proof checking

The [regression test](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
for [decision 1239](../../../decisions/1239_congruence_endpoints.md)
uses a map over an equality of terms. Both compared binaries can check
a proof with no unknown intermediate substitution. Use the test's
`prefix` with module name `congruence` in `congruence.agda`. Append the
following declarations 320 times with `N` replaced by 0 through 319.

```agda
proofN : (t : T) → box (subst var t) ≡ box t
proofN t = cong box (substId t)
```

Agda 2.8.0 checked this control with `--no-libraries --double-check -i .`.
Each [measurement](samples.tsv) used a fresh process on arm64 macOS with
the pinned OxCaml toolchain and
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact congruence.agda`.
All ten checks reported 338 definitions with identical stdout.

| Binary | SHA-256 |
| --- | --- |
| 827 before | `d4dc1eada311c8fcfe43037d6e21ebf2f8acf56455366891b3d7a76122343e39` |
| 829 after | `0706d7a1d6c7b3b18fc5c0dd2b5156fe859e50b6d230955f799694574b71479c` |

| Median of five runs | Before | After |
| --- | ---: | ---: |
| Elapsed seconds | 0.04 | 0.05 |
| User seconds | 0.02 | 0.02 |
| Peak RSS bytes | 20,021,248 | 20,021,248 |
| Retired instructions | 237,601,452 | 238,190,831 |

Median instructions increased 0.25%. Median elapsed time rose by
0.01 seconds. Samples on both builds ranged from 0.04 to 0.07 seconds.
We accept this cost to propagate the endpoints when the proof depends
on hidden arguments.

## Differential cases

On 17 small files Agda 2.8.0 with double checking accepted 12.
The four Ag2O modes agreed on ten acceptances and seven rejections,
with identical diagnostics across modes. The ten acceptances were
previously rejected. They include a constructor, lambda, alias, partial
application, higher-order application, parenthesized head, let binding,
indexed type, monomorphic signature and explicit weakening. All five
Agda rejections also failed in Ag2O, including a hole, a constant map
with an undetermined substitution and inconsistent endpoints.
With `--max-steps 500`, both binaries reported resource status 3 for
the constructor case.

Two Agda acceptances still failed in both builds. In the constructor
test use `cong {T} {Box} box` to supply the hidden types explicitly.
For the other case use the constant map test with
`subwk {single u} {step id} t`. Those paths still compare the
composition before its inputs are sufficiently determined or reduced.

The previous failure at line 492 of logrel-mltt
`Definition/Untyped/Properties.agda` is resolved. The file checked
85 definitions. In graded-type-theory the corresponding failure at
line 1490 moved to a different comparison at line 2583. Run each path
with `ag2o check --jobs 1 --diagnostics compact --include ROOT --include STDLIB/src FILE`
using the pinned fixture roots.

## Package coverage

Add `Definition.Untyped.Properties` to the [previous inventory](../2026_12_14_record_indices/current.txt).
This brings logrel-mltt to 20 of 94 files and the
[47 additional projects](current.txt) to 2,855 of 9,424 (30.29%).
Run the command above with each of `--eval-mode reference`, `cached`,
`native` and `projection`. All four results agreed with no diagnostics.
Agda 2.8.0 accepted the same original file with both pinned libraries
registered and `--no-default-libraries --library=logrel-mltt`.
