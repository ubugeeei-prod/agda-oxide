# Account for local binders when ordering incoherent instances

The [module-local order](2632_incoherent_global_order.md) counted only
definitions. In Cubical Mini the checker ranked the fallback
Reflects-does at 27 and Reflects-snoc≠[] at 28. For the reversed snoc
proof in Data.List.Path, the fallback left a decision procedure for the
element type unsolved. Agda 2.8.0 with `-v tc.instance:30` kept both
candidates through the trial, listed the snoc instance first and
selected it. The candidates were both incoherent.

## Decision

Include distinct binding positions from patterns, lambda arguments and
telescopes in the position of a named instance. Save the count at its
first registration. Counting at the pragma would reorder two existing
instances if there were intervening declarations. Use the same binder
notifications with and without editor navigation. A persistent set
prevents duplicate charges on retries and lets checkpoint forks share
the prefix without mutating each other. The set is bounded by the
module's token count and the positions by its instance declarations.

The all-incoherent comparison still uses the defining module's local
order. Ordinary overlapping instances and local priority are unchanged.
This remains an approximation of Agda's NameId allocation. Generated
names and equal positions across modules can still differ.

## Verification

In a two-module example, six pattern variables in a preceding definition
change which instance comes first. The original checker picked false,
while Agda with `--double-check` and the revised checker pick true.
The tests cover both import orders, the opposite proof and a separate
case with an intervening definition and reversed pragmas. The instance,
session, interface and elaboration suites passed. See the
[package runs and control measurements](../bench/history/2026_12_19_cubical_mini_list_paths/README.md).
