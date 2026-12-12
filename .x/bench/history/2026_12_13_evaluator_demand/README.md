# Evaluator work during checking

Start with dd4b1064 and apply the production changes of each experiment in
order. Use OxCaml 5.4.0+ox in the release profile. The measurements here ran
on macOS arm64, with the pinned standard library and Cubical. Each sample
checks a root and its imports in a fresh CLI process on one worker. The
driver checks the path, declaration count and exit status, alternates binary
and root order, and discards round zero. Wall time includes launch and
collection. The CLI reports remaining kernel steps, family counters, process
CPU seconds and cumulative OCaml allocation. Percentage changes are medians
of within-round ratios. Time columns are separate medians.

## Demand after solving a family

The [five native pairs](demand.csv) compare the baseline to the
[argument demand change](../../../decisions/0948_solved_family_demand.md).
The elaborator makes this decision in every mode.

| Module | Seconds before → after | Wall | CPU | Allocated | Steps before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Rational.Solver | 3.679 → 2.005 | −45.26% | −45.30% | −52.25% | 37,015,417 → 16,115,040 |
| Cubical.Foundations.Cubes.Subtypes | 0.431 → 0.430 | −0.41% | −0.40% | 0.00% | 5,256,841 → 5,256,841 |
| Data.Bool.Solver | 0.249 → 0.239 | −4.19% | −4.22% | −8.65% | 751,104 → 622,243 |
| Data.Nat.Properties | 0.198 → 0.188 | −4.99% | −5.00% | −10.68% | 546,938 → 423,804 |

On Rational, 8,614,670,088 allocated bytes disappear. Skipping unneeded
evaluation also reduces the number of Boolean family hits from 61,312 to
19,711. Subtypes has the same allocation and step count on both sides.

## Replay

Apply [the instrumentation and driver](measurement.patch) to each checkout.
Build each executable and retain it as a separate file. Run the driver from
the root containing the fixtures. The following commands compare base and demand.

```sh
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa rounds.ml -o rounds
./rounds 5 native /path/to/base.exe /path/to/demand.exe
```
