# Erasure module split

The baseline `d725b1f08` and the candidate use OxCaml 5.4.0+ox on Darwin
arm64. Ag2O emits a JavaScript or Wasm module with an explicit `main`
export from the applied-signature natural witness in decision 1543.
Every pair produces identical artifact and declaration bytes.

The comparison sums user and system CPU time over 25 pairs per target,
alternating execution order. The interval is a 95% percentile bootstrap
interval for the paired median with 10,000 resamples.

| Target | Baseline median | Candidate median | Paired median difference | Interval |
| --- | ---: | ---: | ---: | ---: |
| JavaScript | 11.012 ms | 10.781 ms | −0.085 ms | −0.399 to +0.355 ms |
| Wasm | 11.541 ms | 11.535 ms | +0.051 ms | −0.504 to +0.302 ms |

[Raw paired samples](samples.csv)
