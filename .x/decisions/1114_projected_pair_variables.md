# Recover a variable from both projections

The equations at Group.Free line 141 constrain a pair through its
two fields. When both right sides project the corresponding fields
of one rigid variable, use record eta to recover it. Require the same
metavariable and argument spine, two relevant fields and the existing
eta check. Keep scope checking in ordinary assignment.

The unification suite exercises mismatched owners and frozen metas.
The Agda model states the pair law. Reconstruction for larger records
remains open.
[Free group checks and measurements](../bench/history/2026_12_13_free_groups/README.md)
