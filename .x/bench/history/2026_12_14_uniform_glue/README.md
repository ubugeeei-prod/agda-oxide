# A uniform face in Glue transport

[Decision 1379](../../../decisions/1379_uniform_glue.md) covers the
second winding computation in [KleinBottle.Properties](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/HITs/KleinBottle/Properties.agda#L198-L205).
The unchanged file still fails. Its first diagnostic moves from
202:5 (`line2`) to 205:5 (`line1 ∙ line2`) in the candidate. Reference,
cached, native and projection evaluation all reach 205:5. This adds
no file to the Cubical total.

## Equal-output timings

Compare the baseline from `3739e121` with the changed evaluator on
arm64 macOS using OxCaml `5.4.0+ox`. Each sample starts a new process
with default budgets. For the common input, take the first 199 lines
of that Cubical file, rename the module to `prefix199`, and prepend
`{-# OPTIONS --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness #-}`
to preserve the library flags outside the checkout.

```sh
/usr/bin/time -lp "$checker" check --jobs 1 --diagnostics compact \
  --include "$cubical" prefix199.agda
```

Both executables check 31 definitions. The second pair ran in reverse
order. RSS values are the maxima in bytes reported per process.

| Evaluator | Elapsed seconds | Maximum resident bytes |
| --- | --- | --- |
| Baseline | 6.57, 6.53, 6.47 | 500908032, 500301824, 500629504 |
| Uniform face | 6.60, 6.53, 6.48 | 510787584, 509542400, 508477440 |

Both medians are 6.53 seconds. Peak RSS grew by about 9.4 MiB.
Extending the input through line 202 gives 32 checked definitions in
6.82 seconds and 509444096 bytes with the candidate. The baseline
fails on the added proof, so that run measures progress only.

## Differential checks

Run each [test source](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
in the uniform-face case in its own module with `--safe --cubical`.
Compare `agda --no-libraries --double-check` (2.8.0) with
`check --jobs 1 --diagnostics compact --eval-mode MODE` for the four
modes above. Agda and all candidate modes agree on the eleven inputs.
The baseline rejects all eleven.

| Input | Accepted | Rejected |
| --- | --- | --- |
| Identity on Bool | zero extent, matching extent, negated literal | wrong result, incompatible glued image, unsolved side |
| Boolean negation on the common and final faces | false | true |
| Circle | composition of the fibre over the composed image | image composition alone, constant point |

The negation example proves contractibility with an explicit first
projection. A separate probe using Cubical's `notEquiv` instead
remained stuck in the candidate. The rule still requires a computable
contraction on the common face.
