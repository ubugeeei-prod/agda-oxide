# Quote an alias of a clause variable at the original index

In the successor clause of `less-one-is-zero` the written proof
`eq` occupies an alias slot. Its value points to an earlier slot
introduced by the split on `diff`. Counting the alias as a new
variable would shift the indices seen by the tactic.

Follow a bare rigid level only when it is in the current environment
and the target slot evaluates to itself. Preserve any written
arguments on the alias. Constructor-valued slots still lack enough
syntax to distinguish `zero` from `0` and remain unsupported.

In the reduced clause, Agda 2.8.0 with double checking and Ag2O
both verify that `quoteTerm eq` gives `var 0 []` and reject
`var 1 []`. All 24 quotation cases, 84 metaprogramming cases
and the reflection differential pass. The original tactic in
Tactic.Nat.Subtract.By line 137 can now quote the proof. It still
tries to inspect a withheld reflection. This file remains uncounted.
See the [ByEq comparison](../bench/history/2026_12_17_field_aliases/README.md).

The recursive macro in the owned chapter 49 example 17 now reaches
the unquote check. It still fails at line 15, column 42. The diagnostic
is now `Cannot unquote non-canonical type checking computation`, as in
Agda 2.8.0 with double checking. The chapter outcome and both downstream
dumps record that rejection. The lossless dump is unchanged.
