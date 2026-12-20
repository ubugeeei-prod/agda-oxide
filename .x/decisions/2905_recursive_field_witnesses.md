# 2905. Keep recursive field witnesses in lifted pattern lambdas

When shrinking the captures of a lifted helper, replacing solved
metavariables can expand an instance receiver into a record containing
the very field being defined. The resulting bare auxiliary loses the
argument that witnesses a decrease.

If the bounded capture scan encounters an active copattern field,
keep the original checked helper and its instance witness. Charge the
same scan budget for visiting each owner and field. Termination still
checks the call. The reduced example and its nondecreasing variant
agree with Agda 2.8.0 with double checking.

Which clause domains can reflection safely report to Tactic.Try? See the
[measurements](../bench/history/2026_12_20_recursive_field_witnesses/README.md).
