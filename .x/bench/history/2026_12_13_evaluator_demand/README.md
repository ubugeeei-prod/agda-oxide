# Evaluator work during checking

Use the base revision given for each comparison and build with OxCaml
5.4.0+ox in the release profile. The measurements here ran
on macOS arm64, with the pinned standard library and Cubical. Each sample
checks a root and its imports in a fresh CLI process on one worker. The
driver checks the path, declaration count and exit status, alternates binary
and root order, and discards round zero. Wall time includes launch and
collection. The CLI reports remaining kernel steps, family counters, process
CPU seconds and cumulative OCaml allocation. Percentage changes are medians
of within-round ratios. Time columns are separate medians.

## Demand after solving a family

The [five native pairs](demand.csv) compare dd4b1064 to ce210087 with the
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

## Resuming solved metas

These trials also apply independently on ce210087. The [result cache](reuse.patch)
stores selected values. The [selector](select.patch) reads them directly.
The [generalization](resume.patch) also resumes computed bodies without
constructing intermediate lambda closures. Reuse and resume include core
regressions. Both passed the core suite. All CLI results, step counts and
family counts agree. There was other build activity during these measurements.

| Trial, native pairs | Rational | Subtypes | Bool | Nat |
| --- | ---: | ---: | ---: | ---: |
| [Reuse](reuse.csv), 3 | +0.76% / −0.42% | +0.64% / −0.54% | −4.15% / −1.33% | +2.53% / −1.38% |
| [Select](select.csv), 4 | +4.38% / −1.04% | −0.17% / −1.08% | +3.81% / −3.40% | −0.76% / −3.48% |
| [Resume](resume.csv), 5 | +1.65% / −1.86% | +1.95% / −1.63% | +0.05% / −5.15% | −1.64% / −5.08% |

Entries are elapsed time / allocation. In a [second comparison](spines.csv)
of demand, reuse and resume with three measured rounds, the paired changes
in instructions retired were −0.06%, −0.11%, −0.69%, +0.02% for reuse
and −0.14%, −0.97%, +0.29%, −1.59% for resume, in table order. On Rational,
resume's peak RSS fell 0.88% but elapsed time rose 6.65%. Apply
[counted.patch](counted.patch) alongside measurement.patch and build counted.ml
in place of rounds.ml to include Darwin time -lp in the subprocess measurement.
Use `./counted 3 native ./demand.exe ./reuse.exe ./resume.exe`.

To count eligible misses and hits, in the reuse trial return
`(cache.inserted, cache.reused)` in the Families branch of Check.eval_hits
and run one native check per root. Counts in table order were 86,930 / 71,195,
23,399 / 26,316, 27,176 / 18,623 and 21,735 / 15,027. The timed builds
report the original family counters.
[Decision](../../../decisions/0953_solved_spine_reuse.md)

## Classify Boolean families at installation

Compare three builds on c98e88a5. This holds intervening elaboration and
natural-number changes constant. For **without**, take core/term.ml and
elab/expression.ml under agda-oxide/semantics from dd4b1064. **Current** is
c98e88a5 itself and includes the demand change. **Installed** also has the
[call-plan change](../../../decisions/0955_installed_family_calls.md) in
core/term.ml, core/eval.ml and elab/session.ml. Build the three with the
measurement patch, then run the counted driver as above.

```sh
ocamlopt -I +unix unix.cmxa counted.ml -o counted
./counted 5 native ./without.exe ./current.exe ./installed.exe
./counted 3 reference ./without.exe ./current.exe ./installed.exe
```

**Combined change from without to installed** ([native](native.csv) and
[reference](reference.csv)). Elapsed seconds include the time wrapper.
Ratios use the matching round for each mode. These are independent checks
of four roots with their imports, so summing times would count shared
imports more than once.

| Mode | Module | Seconds before → after | Wall | Instructions | Allocated | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Native | Rational | 3.630 → 1.955 | −46.11% | −48.98% | −52.58% | −19.74% |
| Native | Subtypes | 0.436 → 0.430 | −0.09% | −0.18% | 0.00% | +0.11% |
| Native | Bool | 0.246 → 0.237 | −4.55% | −5.53% | −8.66% | −1.82% |
| Native | Nat | 0.196 → 0.186 | −5.35% | −6.74% | −10.69% | −2.50% |
| Reference | Rational | 3.620 → 1.967 | −45.62% | −48.24% | −51.89% | −21.20% |
| Reference | Subtypes | 0.429 → 0.432 | +0.54% | +0.03% | 0.00% | +0.05% |
| Reference | Bool | 0.242 → 0.228 | −5.78% | −5.72% | −9.48% | −1.66% |
| Reference | Nat | 0.195 → 0.183 | −6.27% | −6.87% | −11.70% | −2.27% |

**Increment from current to installed in native mode**

| Module | Wall | CPU | Instructions | Bytes saved | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Rational | −1.26% | −1.28% | −0.96% | 54,088,600 | +0.08% |
| Subtypes | +0.06% | +0.08% | −0.17% | 18,464 | +0.11% |
| Bool | +0.26% | +0.19% | +0.04% | 49,552 | 0.00% |
| Nat | −0.65% | −0.60% | −0.06% | 46,552 | −0.07% |

Both builds consume identical steps and have the same family and native
hit counts on each root. Reference allocation is unchanged. The two
exploratory dispatch variants also used five native pairs each. The first
[shared plan](dispatch.csv) keyed promotion by the descriptor and still
called the family helper at every arity in apply_definition. A [second
variant](unary.csv) also eliminated the singleton list on eligible direct
calls. These reduced instructions on Rational by 0.76% and 0.57% respectively.
The installed version keeps one family dispatch, filters for a single
argument and keys promotion by tree. Other builds were active during some
trials. The small elapsed differences on the shorter roots are inconclusive.

### Checking the family boundary

The first nine lines of the input are below. Append 512 declarations
named v0 through v511. For even i use `vi : F false` and `vi = 42`.
For odd i use `vi : F true` and `vi = true`, each on two lines.

```agda
module trial where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
F : Bool → Set
F false = Nat
F true = Bool
main : (b : Bool) → F b
main false = 42
main true = false
```

Current and installed accept 514 definitions at 3,781 steps and exhaust
the budget at 3,780 in all four evaluator modes. The cached and native
evaluators select 514 leaves, including 507 confirmed native results in
native mode on this host. Replacing the final true with 42 yields the same
Nat versus Bool diagnostic at line 1033, column 8. All four evaluators
also checked the safe term and eval specifications, consuming 2,874 and
146,671 steps respectively.

## Replay

Apply [the instrumentation and driver](measurement.patch) to each checkout.
Build each executable and retain it as a separate file. Run the driver from
the root containing the fixtures. The following commands compare base and demand.

```sh
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa rounds.ml -o rounds
./rounds 5 native /path/to/base.exe /path/to/demand.exe
```
