# Choose the reachable seed for a two-seed natural recurrence

The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) used to require
a step for `f (k + 2)` to use both `f k` and `f (k + 1)`. Computing
both anyway could spend fuel on a helper or report overflow in a seed
that the source never reaches.

Classify calls by the argument bindings already checked during lowering.
A repeated call still reads the same answer. Keep all extra parameters
fixed. When a step needs just one result, rebuild with the corresponding
schedule. As with recursive call discovery, each of the eight possible
targets allows at most one refinement. The final pass checks all
bindings and charges the entire expansion against the visit limit.

| Reads | Seed for input n | First k | Advance | Outer steps |
| --- | --- | ---: | ---: | ---: |
| Older | n mod 2 | n mod 2 | 2 | ⌊n / 2⌋ |
| Recent | 0 if n = 0, otherwise 1 | 0 | 1 | max(0, n − 1) |
| Both | Own seed below 2, otherwise both | 0 | 1 | max(0, n − 1) |

Select the seed before evaluating its helpers. Use the low bit to
compute parity. The older-only loop starts with an even remaining
distance and subtracts two per step. A live step computes at most
the original input, so internal index addition fits. The same bound
holds for a one-seed fold advancing by one. Source arithmetic keeps
its range checks. The portable loop can return a terminal split
directly when its destination is exactly the result register.

## Evidence and scope

[Older, Recent and LiveIndex](../../agda-oxide/semantics/jit/runtime/nat_jit.agda)
relate the schedules to their recursive specifications, including
fuel, failure and the live index bounds. They model seeds and steps
as abstract computations. They do not establish correctness of
nested helper lowering, instruction selection or machine code.
Agda 2.8.0 accepted the file with `--safe --without-K --no-libraries
--double-check`. Each of the four Ag2O evaluators checked 648 definitions.
Changing the older seed, advance or decrement, changing the recent
seed or starting index, and weakening the live bound by one each
broke a proof in a separate local copy.

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml),
[command tests](../../agda-oxide/bin/agx_test.ml) and
[measurements](../bench/history/2026_12_14_single_answer/README.md)
exercise the implementation. General nested recursive case trees
remain outside this lowering.
