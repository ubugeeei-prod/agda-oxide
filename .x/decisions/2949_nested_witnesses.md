# 2949. Check the input of a nested application before splitting its witness

In a nested application such as `apply (apply q refl) p`, the input p
can determine an index needed by the first witness. Comparing the result
too soon can split the witness into independent record projections.
Check the input first when its domain is blocked on an applied call,
the earlier argument is a parenthesized named application at an eta
record type and the other arguments are ready. Keep the macro exclusions.

The reduced trace passes. Incorrect indices and a bare literal constraint
remain rejected here and by Agda. Lint and 991 named cases passed. Which
other applications need the same witness before projection? See the
[measurements](../bench/history/2026_12_21_nested_witnesses/README.md).
