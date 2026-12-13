# Compile unary natural functions once for a host linker

A closed executable specializes every argument. A batch JIT program can
accept runtime inputs but must prepare a new executable mapping in each
process. Give the same checked unary plan a host object destination.

Keep the zero-argument ABI and default commands unchanged. The new
`build --nat` flag selects the unary plan explicitly. A distinct exported
name, `agx_entry_nat`, prevents linking the zero-argument wrapper by
mistake. The bridge verifies the one-argument signature, command bounds,
single block and instruction restrictions for both unary destinations.
The object destination uses Cranelift's host object writer directly.

The JIT already validates the OCaml argument. Add an unsigned limit
check inside the object so a C caller cannot supply a negative or
oversized I64, even to a constant function. Carry the failure through
each branch and return the all-ones sentinel. The executable wrapper
parses one bounded list, evaluates in order and publishes only after
the entire list succeeds. The library returns bytes within the caller's
output budget. Files and the host linker stay at the CLI boundary.

[Native tests](../../agda-oxide/bin/agx_test.ml) link a C consumer, probe
both range boundaries and compare the two batch paths through 4,096
inputs. The [measurements](../bench/history/2026_12_14_unary_object/README.md)
separate building from running. Dynamic recursion and a unary CLIF dump
remain open.
