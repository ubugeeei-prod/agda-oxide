# Compare a partial environment operation with a local variable

The environment drop (extend ρ a) reduces to ρ only after receiving
an index. When application heads match, allow an applied definition
with a remaining binder opposite a variable in the existing
[fresh argument comparison](2501_partial_rewrite_arguments.md).
Keep the same depth and readiness checks. Conversion at the fresh
variable must succeed without solving metas.

The previous checker rejected the reduced rewrite. Agda 2.8.0 with
double checking and the new checker accept one drop and reject
skipping another entry. Abstraction, auxiliary, elaboration and
differential tests passed. The enclosing proof in MLTT.Consequences
also needs transport through a pattern inversion. The control's mean
user time rose about 3% while mean instruction counts differed by
less than 0.1% under concurrent load.

See the [control measurements](../bench/history/2026_12_18_partial_environment_arguments/README.md).
