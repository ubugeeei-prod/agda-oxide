# Local access to publicly opened record modules

In Graded Type Theory fbe73619, Agda 2.8.0 accepts the untouched
[logical relation](additions.txt) with standard library 2a5a0dec and
no default libraries. The datatype telescope change alone still
reports an unsupported module application at 1094:14. After the
[scope fix](../../../decisions/1914_local_module_exports.md), ag2o
check --jobs 1 --diagnostics compact with those two include roots and
default budgets reports 2,108 definitions in each of reference, cached,
projection and native modes.

## Control

Use the pinned development compiler. Define M (n : Nat) with a record R
and a field a : Nat. Repeat this section with 240 distinct module names.

```agda
module At (A : Set) where
  open M public using (module R)
  f : ∀ n → M.R n → Nat
  f n r = M.R.a r
```

The qualified call keeps both versions successful while still opening
the record module in every section. Agda accepted the control with
--safe --without-K --double-check. The same checker command reported
243 definitions with byte-identical stdout across [eight alternating
pairs](samples.csv) under /usr/bin/time -lp. Compare the preceding
datatype change (hc4) to that change plus this one (rc1), both on
9f64ef4ee. Mean elapsed was 10 ms on both, instructions −0.016% and
peak RSS −0.010%. No measurable speedup is claimed.
