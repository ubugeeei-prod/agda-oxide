# Inference in a datatype parameter telescope

Against 9f64ef4ee (pre), compare the [datatype change](../../../decisions/1912_datatype_telescope.md)
on the pinned development compiler. The input starts with a datatype
T (n : Nat) with one constructor and a generalizable n : Nat. Repeat
the following declarations with unique suffixes from 1 through 400.

```agda
data View (x : T n) : T n → Set where
  intro : View x x
```

Agda 2.8.0 accepted Batch.agda under --safe --without-K --double-check.
All runs of ag2o check --jobs 1 --diagnostics compact Batch.agda gave
identical output (802 definitions). Use eight alternating process pairs
under /usr/bin/time -lp per variant on a shared Apple Silicon host.

| Variant | Mean instructions | Mean peak RSS | Mean elapsed |
| --- | ---: | ---: | ---: |
| [Infer all typed lists (hc3)](unconditional.csv) | +6.87% | +2.87% | 22.50 to 23.75 ms |
| [Keep simple names direct (hc4)](final.csv) | +0.30% | −0.16% | 21.25 to 22.50 ms |

User CPU was 10 ms at the timer's resolution. This isolates the
overhead on simple declarations. The pre-change checker rejects both
new positive regression cases, so their elapsed times are not comparable.

The final candidate checked all 1,187 pinned standard library v2.4
modules in reference mode with two jobs (batches of 1,024 and 163).
Both output streams match the [recorded digests](../2026_12_15_package_replay/README.md).
Standard output SHA-256 was
`e417dd90492b07cd31b71ca8e28e62478f37c28cbb1ce095e49a65643363a1e9`
and warnings were
`5ecd02bb52d0017b7471027b0c97387f484ba70059d3b53500230f2cb1865113`.
