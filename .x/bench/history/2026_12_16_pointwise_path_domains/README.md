# Pointwise path domains in Cubical Mini

[Decision 2233](../../../decisions/2233_pointwise_path_domains.md) · [Additions](additions.txt) · [Samples](samples.tsv)

With pinned OxCaml 5.4.0+ox, `8d89c4b1c` failed both roots at
`Foundations/Pi/Properties.agda:67:50`. The change checked all 54
definitions and the re-export in fresh processes with `check --jobs 1`,
`--include .x/fixtures/git/cubical_mini/src`, each of the four
`--eval-mode` values, package options and default limits. Both roots
are absent from the [previous list](../2026_12_16_sigma_properties/current.txt).

Agda 2.8.0 accepted both unchanged files at pin `fba95bc96` with
`--no-default-libraries` from the package root. With the additional
`--double-check` option the upstream checker stopped in the existing
dependency `Foundations/Prim/Extension.agda:20` with `RelevanceMismatch`.

## Focused checks

The [first expression context case](../../../../agda-oxide/semantics/elab/expressions/expression_context_test.ml)
reduces the failure to a lambda whose domain comes from the last
operand. In a standalone module named `Direct`, each mode checked 13
definitions at 1,088 steps and reported resource exhaustion at 1,087.
Upstream Agda with `--no-libraries --double-check` and all four modes
agreed on four successes and seven rejections. The controls cover
a typed binder, equivalent witnesses under eta, ambiguous witnesses
without eta, missing evidence, a non-function action, a hole, incorrect
path endpoints and two wrong operand types.
An additional negative case checks that a record field from the
newly inferred domain competes with a global instance. The upstream
checker and all four modes report both candidates.

The expression, instances, elab, metas and heads suites passed 583
named cases including the differential tests.

## Prior coverage and cost

[Four runs](controls.tsv) measured the 75 previously recorded Cubical
Mini roots in list order, one reference-mode process per run, using
the same flags as above and macOS `/usr/bin/time -lp`. The baseline is
`8d89c4b1c`. The candidate adds this change only. All four outputs
matched byte for byte. Mean wall time rose 1.81%, user time rose 3.74%,
peak RSS rose 0.30% and retired instructions fell 1.15%. Wall times
varied from 6.76 to 8.70 seconds on the shared machine. Two runs per
version do not establish a timing improvement.
