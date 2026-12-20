# Compare nested boxes before specializing their walls

The [change](../../../decisions/2879_natural_compositions.md) targets repeated composition over a closed
datatype. The new case in `definition_body_test.ml` compares two
copies of eight nested boxes. On pinned OxCaml release builds, the
minimum passing reference `check --max-steps` decreased from 54,781
to 540 (binary search, identical five definitions). Agda 2.8.0 with
`--double-check` and all four ag2o modes accept the example and
reject a change of the innermost input from 1 to 2. The rejection
is a typing error. For a path whose endpoints each use five
boxes the minimum rose from 3,310 to 3,372 steps.

[Controls](controls.tsv) alternate b8abd7897 (A) and this change
(B) in two ABBA blocks. Each fresh process checked all 34 definitions
of `Cubical/HITs/KleinBottle/Properties.agda` at f92da774 in
reference mode with one job. Mean user CPU increased from 3.110 to
3.145 s. Maximum RSS went from 314,933,248 to 315,752,448 bytes.
The full IntMod file still hits the default 100 million steps.
There is no new package credit in this measurement.
