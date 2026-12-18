# Wait for the index of a pattern lambda

Miller's `Syntax.NbE.Properties` passes a membership eliminator to
`eval-∘` before supplying the term that determines the list. Splitting
on `zero` first compares an unknown list with a cons.

When deciding whether to postpone a pattern lambda, inspect the index
arguments of a defined datatype for a directly flexible head. Walk only
the indices in the reversed spine and charge each step. Keep parameters
and nested rigid applications out of this test. The existing obligation
still requires a complete split and checked branches.

Agda 2.8.0 with `--double-check` and the local checker agree on the
grouped application and reject its ill-typed branch. The original
checker rejected the valid branch before its body. Miller now checks
22 of 35 paths, up from 16. The remaining 13 encounter a projection
comparison in `Unification.Injections`.

See the [control measurements](../bench/history/2026_12_18_membership_indices/README.md).
