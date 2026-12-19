# 2818. Infer the path domain of a composition section

In SuspensionMap, delaying `cong ((snd f (~ k)) ∙_) ...` until the
double composition filler had been checked left an implicit argument
unsolved. The section can supply the missing path domain first.

Inspect the type of a resolved trailing operator after the leading
implicit arguments. Check the section immediately if its first two
explicit inputs are saturated builtin paths. Stop at an instance and
keep the usual type and endpoint checks. The focused filler example
checks both a correct endpoint and an incorrect one against Agda 2.8.0.
The full module exercises the scheduling regression. See the
[control](../bench/history/2026_12_20_suspension_sections/README.md).
