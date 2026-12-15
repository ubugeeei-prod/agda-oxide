# Pointwise equality in a pattern lambda

The [application test](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
for [decision 1238](../../../decisions/1238_pointwise_endpoints.md) checks
`false → sym (subwk t) ; true → refl` as the proof passed to `mapEq`.
The previous build reported an unsolved implicit argument at `subwk`.
Both builds checked the control with explicit `subwk {σ} {step id} t`.

For the timed input `pointwise.agda`, change the module name in that test
to `pointwise` and use the explicit control. Keep all definitions through
`sym` once. Repeat the declaration and definition of `proof` 160 times
with names `proof0` through `proof159`. Agda 2.8.0 checked this workload
with `--no-libraries --double-check -i .`. Both Ag2O executables reported
336 checked definitions with identical output.

Run each [sample](samples.tsv) in a new process on arm64 macOS with the
pinned OxCaml toolchain. The command was
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact pointwise.agda`.

| Binary | SHA-256 |
| --- | --- |
| 824 before | `de1dcbe64a28028d48a72ed904750e6b948ccdfe46e82930473460419a679bc2` |
| 825 after | `96ee5ea17009a4b90a6c5791bf9edcd7b1e8d77c522624728bb9b7385c326d71` |

| Median of five runs | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.03 | 0.04 |
| User seconds | 0.02 | 0.02 |
| Peak RSS bytes | 22,986,752 | 23,166,976 |
| Retired instructions | 341,560,221 | 349,948,785 |

Waiting for the second endpoint even with the explicit proof costs
2.46% more instructions and 176 KiB of peak RSS on this repeated case.
The wall-time increase is one timer tick. Retain that cost to allow
the proof with omitted weakening and substitution arguments.

We compared 11 one-file cases with Agda 2.8.0 under double checking.
Reference, cached, native and projection modes agreed on five acceptances
and six rejections. The negative cases include a reversed proof, an
inconsistent substitution, an omitted branch, a hole, incorrect
reflexivity and a blocked natural-number subtraction. Three accepted
cases had previously failed. On the single-copy proof and its explicit
control, `--max-steps 500` returned resource status 3 in both builds.
With 1,000 steps the previous build rejected the inferred proof and
accepted the control. The new build accepted both.

For `Definition/Untyped/Properties.agda`, graded-type-theory advanced
from line 1386 to 1490 and logrel-mltt from 446 to 492. Both still
failed on `cong suc (trans (subst-wk m) (subst-id m))`.
Neither file contributes to coverage in this comparison.
