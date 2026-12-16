# Anonymous definitions before record fields

[Decision 2312](../../../decisions/2312_record_prefix_instances.md)
admits a bare underscore in the existing definition head check.
[Raw samples](runs.tsv) compare pinned OxCaml release builds on an Apple
M5 Pro. The baseline rc1 has the checker from 021553823. The pre1 build
adds the prefix fix to the same implementation. Run each input in a fresh
process with `ag2o check --jobs 1 --include . --diagnostics compact FILE`.
Both builds produced identical output on each common input.

* NamedBatch repeats the Package record from the new test 360 times in
  the same parameterized module, with names Box1 through Box360 and
  the instance named value. Both check 3,243 definitions. Median wall
  time was 80 ms for both. One 1.06 s candidate sample raised mean wall
  time by 306%. Mean user time was unchanged, mean RSS fell 0.04%, and
  mean instructions rose 0.66%.
* [RecordBatch](../2026_12_16_cubical_field_overloads/README.md) checks
  320 public record openings. Mean user time was 10 ms for both, mean
  RSS rose 0.08% and mean instructions fell 0.30%. Wall times were 10
  to 20 ms. These runs support no speed claim.

On Cubical f92da774, Algebra/CommAlgebra/Base.agda previously failed
at line 43. The reference evaluator now checks all 234 declarations
at the default budget. The two outcomes have different work and are
excluded from the timing comparison.
