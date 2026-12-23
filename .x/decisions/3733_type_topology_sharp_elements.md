# Check Locales.LawsonLocale.SharpElementsCoincideWithSpectralPoints in TypeTopology

Agda 2.8.0 and all four evaluation modes accepted the unchanged
root with its project flags. Release 36de905b3 checked 964
definitions per run. Peak RSS ranged from 365,903,872 to
370,130,944 bytes. The release suites passed 229 evaluation,
432 unification, 25 binder and 60 module application cases as
well as the termination suites and differential checks.

This combines [record method visibility](3720_record_method_visibility.md),
[projected let indices](3725_projected_let_index.md),
[retained proof inspection](3726_retained_clause_calls.md) and
[solved index polarity](3731_solved_index_polarity.md).
The earlier diagnostic runs that exceeded an external memory
guard do not count. The acceptance breakdown uses the original
audit classifications. PointsOfPatch still needs its own check.

See the [replay and cumulative inventory](../bench/history/2026_12_23_type_topology_sharp_elements/README.md).
