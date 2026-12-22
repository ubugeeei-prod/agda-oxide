# Settle closed pairs of blocked fields

agda-unimath's `subfinite-indexing` was recorded as checked and reported a
type error at 395:30 after `17beb7b51`. Building each implementation
commit since `f06f806e5` isolated that change. It gave
[two pair shapes](3573_blocked_pair_witnesses.md) the bounded query for
pending metavariables. Past the bound, a closed pair stays pending.

Removing the unary witness left the error. Removing the second blocked
field restored the module. Keep the bound for the unary witness and use
the full query again for two blocked fields. The motivating
`Circle.Induction` still exceeded its budget with the bound, so no
recorded module depends on it.

The test checks a closed pair past the bound and an open pair in all four
evaluators. Why a pending pair becomes a type error at this definition,
instead of only delaying it, remains open.
