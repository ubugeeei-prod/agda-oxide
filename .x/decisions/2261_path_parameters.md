# 2261. Quote the inferred parameters of a path application as a signature

For a path p at a point i the elaborator inserts a level, family and
two endpoints before the written p and i. Ordinary readback can turn
a named endpoint into a large constructor tree. On a later application
of the path, conversion has lost the opportunity to compare calls to
the same function before inspecting their images.

Use the same [signature reader](1344_lossy_copattern_signatures.md) as
other inferred signatures for these four arguments. Under lossy
inference it preserves the head and arguments of a retained call. If
an argument escapes the telescope, ordinary quotation takes over.
Keep the point check and the application of the semantic family to
the checked point unchanged. Other inference modes, operand capture
and active rewriting still use ordinary quotation. In particular this
does not change the reader used to test for unsolved holes.

The PathParameters lemma states congruence for the two endpoints
given equality with the images. It assumes those equalities. Native
tests check a shared tree, a smaller budget and a swapped endpoint.
See [measurements](../bench/history/2026_12_16_path_parameters/README.md)
for the first complete diagnostic check of this GroupPath revision in
this series. The standard budget is still the target.
