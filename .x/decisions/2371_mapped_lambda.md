# 2371. Check a mapped lambda before a path macro

In Algebra.Determinant.Base at line 601, a congruence maps a written
lambda over the solution of a ring equation. The domain of the lambda
is an implicit argument. Normally it helps to check the path first,
for example when a path over functions determines how to interpret a
binder in a substitution family. Here the path comes from a macro that
needs to read the goal. At the first invocation even the carrier was
still unknown.

When the expected result is a path and the proof operand is a macro,
let the ordinary application planner handle the lambda and the proof.
The existing rule from [decision 2370](2370_path_macro_images.md)
checks the map first and uses the comparison of its images to infer
the proof endpoints. Ordinary proofs keep their previous priority.
There is no special rule for arithmetic or for a particular macro.

The reduced example with an explicit Nat carrier already worked.
Quantifying the carrier reproduced the failure on 5c72b3a39. The
new regression test checks that an opaque map applied at zero on
both sides succeeds while changing one image to the image of one
fails with a path mismatch. Agda 2.8.0 and all four Ag2O modes agree.
The accepted input passes at 10,066 steps per module, with Resource
one step below the cutoff.

The release test run passed 3,165 named cases. [Paired measurements](../bench/history/2026_12_17_mapped_lambda/README.md)
cover a small import graph and the ordered ring properties that also
use mapped proof macros. Full module coverage is tracked separately.
