# Comparing paths with projected carriers

[Decision 2314](../../../decisions/2314_projected_path_carriers.md)
changes retry order after an eta expansion. Pinned OxCaml release builds
at ef33c15f8, without (un0) and with (un1) that change, checked identical
inputs in fresh processes on an Apple M5 Pro. Each invocation used
`ag2o check --jobs 1 --diagnostics compact --include . FILE`.
All samples for each input matched the first stdout byte for byte.

* Explicit repeats the pointwise example from the regression with 320
  distinct declarations. Supply the endpoint argument to reflexivity
  explicitly as `λ x → refl {x = fst f x}` so both builds accept it.
  The standalone file imports only the necessary builtins. It has 328
  definitions. The implicit version failed on un0 and is excluded.
* [NamedBatch](../2026_12_16_record_prefix_instances/README.md) checks
  360 named instances and dependent field types.

Mean relative changes including all samples follow. A 1.19 s baseline
in the [first run](initial.tsv) skewed the wall time. The [repeat](repeat.tsv)
doubled the sample count. User time is coarse on these short runs and
rose on NamedBatch in both series. No speedup is claimed.

| Input | Pairs | Wall | User | Peak RSS | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Explicit | 4 | −80.58% | 0.00% | +0.11% | −0.90% |
| Explicit | 8 | −4.08% | −5.00% | +0.15% | −0.04% |
| NamedBatch | 4 | +14.89% | +15.79% | −0.23% | +0.05% |
| NamedBatch | 8 | −2.20% | +5.88% | −0.05% | −0.05% |
