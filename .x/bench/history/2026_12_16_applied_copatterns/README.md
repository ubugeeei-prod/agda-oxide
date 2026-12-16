# Constructor applications in mixed projection clauses

Compare borrow (f07d5c22c) with mixed ([2273](../../../decisions/2273_applied_copatterns.md))
on the shared M5 Pro, pinned 5.4.0+ox release profile.

Take the first passing example in the applied constructor case of
[copatterns_dependent_fields_test.ml](../../../../agda-oxide/semantics/elab/clauses/copatterns_dependent_fields_test.ml).
Name the module Packed. Use unrestricted builtin imports and `open Box`
as in the initial reproduction. Name the second module Paren and
replace every `make suc n` with `make (suc n)`. Run each process
with the same file supplied 300 times to `check --jobs 1 --diagnostics compact`
under macOS `/usr/bin/time -lp`.

All [six processes](runs.tsv) checked nine definitions 300 times.
Reports on Paren match byte for byte. Packed gives the same output
after substituting the file name. The old build rejected Packed at
the outer projection. For Paren the mean instruction counts were
7.080 and 7.069 billion, mean user CPU 0.415 and 0.425 seconds,
and mean elapsed 1.455 and 1.700 seconds. The new elapsed samples
straddle the old range. This does not establish a speed improvement.

At upstream Cubical f92da774, Algebra/Group/Instances/IntMod.agda
reached line 40 and failed with the old binary at 130 million steps.
The new binary accepted all 40 definitions at the same diagnostic
limit. At 104 million steps it still ran out of fuel. Keep this
root out of the default coverage set pending a separate replay.
