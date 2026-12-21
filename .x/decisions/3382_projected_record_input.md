# Infer the function domain before checking a projected field

A field such as `f _ .fst` can refine the lambda input to a function
with a runtime argument. In a nested application the enclosing result
may subsequently require that same argument to be erased. Committing
to a quantity before checking the result then rejects a valid term.

When an untyped lambda builds a record, look for fields that project
after applying its input. Wait only if the expected input type remains
flexible. Charge each field visited. Replay checks the actual arguments,
the projection, and the result type.

Agda 2.8 accepts both the inferred argument and the explicit correct
index in the reduced case. It rejects the wrong index and the wrong
projection. The tests cover all four. The pinned Equality module
`Erased/Level-1` advances from 2431:97 to an unsolved argument at
3030:100. This does not add a recorded success.

See the [control measurements](../bench/history/2026_12_21_projected_record_input/README.md).
