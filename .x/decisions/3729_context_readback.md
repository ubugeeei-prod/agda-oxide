# Read the slots of a refined context through one table

A split replaces one slot of a context and evaluates every newer slot again
from its syntax. Each slot was read back with a table of its own, so a
structure that several slots mention was read once per slot. Keep one table
for the types and one for the cells of a refinement. All of them are read at
the same level, and nothing assigns a meta between two of them, so an entry
is the term that the next read would produce.

The tables found their bucket with `Hashtbl.hash`, a call into the runtime
that spends its bounded prefix on binder names and flags. `Readback.Key`
reads the head, four arguments or captures at two depths, and a chain of
eight newest arguments, without a call or an allocation. Lookups still
compare identities.

The key has to tell apart values that share a shape. A first version gave all
literals one key. The shared graph in `eval_quotation_test` then lost its
sharing and reached 125 GB, while 550 corpus files showed no difference. The
key now covers literals and nested values, with a test for each case.

[Measurements](../bench/history/2026_12_23_context_readback/README.md).
