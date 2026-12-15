# Keep the implicit argument generator in the binder test executable

Separate the generated implicit argument differential from the handwritten
binder examples. `binders_test.ml` registers the same suites in order,
calling `Binders_implicit_differential_test.run` after the binder examples.
Both modules belong to the existing `binders_test.exe` in `tests.dune`.
The replay inventory uses that ownership to associate the helper's
`AGX_IMPLICIT_DUMP` with the original executable. The seed, count,
generator and 3,000 pinned verdicts are unchanged.

On `f6d168a27` the original and split test progress logs matched byte
for byte across all 21 named cases. The seed 1771 dump produced the same
32 files and verdicts in both builds. All nine replay command tests passed.
Running `replay_run.exe --seed 1771 --count 32 --jobs 1 implicit` with
pinned Agda 2.8.0 gave 32 agreements and no undecided cases.
