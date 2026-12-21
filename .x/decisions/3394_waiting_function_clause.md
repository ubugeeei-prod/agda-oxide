# Retain quantity obligations on blocked function clauses

With two unresolved indices, applying a family can determine which
clause produces a function before the argument fixes the other index.
The function type's quantity check can then be waiting on that second
index. Discarding the unique choice at this point rejects a valid
application.

For the full-context nullary replay, keep a waiting Pi at its original
sort as a typed obligation. Publish it only after the trial commits
and only if there is no outer rollback. The final quantity check must
still succeed. Reject immediate conflicts and keep successor field
ownership separate from the Pi obligation.

Agda 2.8 and the regression accept an erased parameter, reject a
runtime capture after the second index resolves and reject an
unsolved argument. The pinned Equality module `Erased/Level-2`
moves from 237:18 to another unsolved argument at 353:15.

See the [control measurements](../bench/history/2026_12_21_waiting_function_clause/README.md).
