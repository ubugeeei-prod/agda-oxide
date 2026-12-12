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

## Application specialization

Apply one patch at a time on ce210087. Compare to demand in native mode
with three measured pairs for collect, body and single and four for con.
Each cell gives the paired change in elapsed time and in allocated bytes.

| Patch and data | Rational | Subtypes | Bool | Nat |
| --- | ---: | ---: | ---: | ---: |
| [collect](collect.patch) · [CSV](collect.csv) | +1.43% / −1.71% | +2.91% / −1.27% | +3.48% / −1.45% | +1.99% / −1.51% |
| [body](body.patch) · [CSV](body.csv) | +0.24% / −1.55% | +2.82% / −3.96% | −0.14% / −0.24% | −0.56% / −0.24% |
| [single](single.patch) · [CSV](single.csv) | +1.37% / −1.55% | +3.26% / −3.96% | +0.38% / −0.24% | +0.47% / −0.24% |
| [con](con.patch) · [CSV](con.csv) | +1.37% / −1.28% | +1.18% / −1.25% | +0.42% / −0.19% | −0.23% / −0.15% |

Collect builds final constructor fields and neutral spines in bulk. Body
checks for an exact binder prefix after the field-call plan misses. Single
uses the prefix scan alone. Con specializes only syntactic constructors
after collecting all operands. All retained step and family counts match.
Single and con each passed the core suite with the extra tests in the
respective patch. See the [decision](../../../decisions/0949_application_specialization.md).

## Replay

Apply [the instrumentation and driver](measurement.patch) to each checkout.
Build each executable and retain it as a separate file. Run the driver from
the root containing the fixtures. The following commands compare base and demand.

```sh
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa rounds.ml -o rounds
./rounds 5 native /path/to/base.exe /path/to/demand.exe
```
