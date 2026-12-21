# Refine indices with projected neutral calls

The [31 examples](examples.tsv) cover the earlier pair cases,
rigid and opaque applications, cycles, altered projections and
wrong equalities. The checker agrees with Agda 2.8.0 double
checking on 30. It now accepts eight more and retains all 15
rejections. The remaining false rejection uses a local function
as the receiver. Lint and 108 index cases passed. All four evaluators gave the
[same outcomes](combined.tsv) after including the sibling field
change on `097b32a33`.

In the [reference ABBA run](controls.tsv), A includes the
copied pair change on `f0e1d6b70` and B also includes this
change. The 889-definition control changed from 0.025 to 0.030 s
mean user time. Mean retired instructions rose from 337.1 to
344.6 million under load. For the incorrect equality, both builds
took 0.030 s mean user time. The [repeat](repeat.tsv) gave
0.030 s user for both controls in both builds. Peak RSS on
the positive control changed from 29,212,672 to 29,130,752 bytes.
