# Wait for a local pair family before checking a path helper

A local function in TypeCategory splits a single pair and returns a
path. Its second field type is inferred from the surrounding use.
An inner helper applies a projected equality at an interval point.
Checking that helper first leaves the hom type of the result unknown.

Use the existing postponement for open domains of local path clauses
also for a single explicit constructor pattern with a local where
block. Retain the original scope and check every clause after the
surrounding use constrains the family. An unused hole still fails.

The [definition tests](../../agda-oxide/semantics/elab/clauses/definitions_test.ml)
separate a path from a function on naturals and reject a wrong
endpoint and a remaining hole. Agda 2.8.0 agrees on the reduced
examples. Together with [mapped paths](1132_mapped_paths.md) this
checks the 92 definitions of TypeCategory. Are more local helpers
eligible without delaying failures for closed domains?
