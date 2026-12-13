# Demand a projected path only at transport

The [record composition change](1079_record_composition.md) opened the
transported path at every record projection. Five Codata modules
then exhausted the default work budget. A single Codata.Everything
request passed before the change, passed with just the function-field
rule, and exhausted with both projection rules.

Keep the projection and the original endpoints on the path eliminator,
as for [ordinary path applications](1055_path_demand.md). Open the
projected point when it supplies the type line for a transport at
extent zero. The existing universe composition checks still decide
whether this transport computes. Conversion can demand a retained
eliminator using the existing spine rule.

The evaluator test checks that a projection adds no work steps and
preserves the eliminator in all four modes. The unchanged Sets and
Codata.Everything sources now both pass. See the [replay and control](../bench/history/2026_12_13_projection_demand/README.md).
