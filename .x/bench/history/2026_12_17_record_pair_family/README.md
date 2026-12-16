# Later fields constrain dependent pairs

[Decision 2336](../../../decisions/2336_record_pair_family.md) extends the
field telescope check. The [controls](controls.tsv) use Agda 2.8.0
with `--no-default-libraries --ignore-interfaces --double-check` and
all four release evaluators. Labels group matching diagnostic classes.

- d is the successful record from records_parameter_types_test.ml.
  e removes the second field, f constrains the family to constant unit,
  g changes the first index on the left to x, and h uses two field blocks.
- a uses an associative product path as in GradedRing.Base, without
  a constraining field. In c a later field passes that path to a
  function requiring both pairs to have type Σ I G.

The [first run](first.tsv) and [reverse order](repeat.tsv) compare
tg11 (aab241e8b) with gf3 (this change) using OxCaml 5.4.0+ox, release
profile and a shared Apple M5 Pro. Run `ag2o check --jobs 1 --include .
--diagnostics compact FILE` in Cubical f92da774. Base and GroupPath
refer to Cubical/Algebra/Ring/Ideal/Base.agda and
Cubical/Algebra/Group/GroupPath.agda. Each process used the default
reference evaluator. The output bytes matched for each input.

Mean user time changed by +8.11% and +1.47%, then −0.25% and −1.05%.
Mean retired instructions varied by less than 0.1% and peak RSS by
less than 0.1% in each comparison. The timings do not establish a
speedup. No new coverage entry follows from the reduced tests.
