# Expose module arguments in reduced equalities

A macro that checks a marked argument after reducing an equality
expects the name of the original definition and the module arguments
before the written operands. Ordinary inference keeps the copied name.
Retain this distinction for transparent, applied module copies with a
direct reference to their registered member. Recover the checked
prefix from its body, instantiating solved arguments while preserving
named operands. Leave fields and sealed copies alone. Restrict this
step to the original context without exclusions or active rewriting.

Agda 2.8.0 with double checking and all four release evaluators agree
on eleven probes. They find the original marker under another call,
on the right, through a reexport, with an inferred level and with or
without NOINLINE. They reject the wrong module argument, a named
argument in place of literal syntax and inspection before reduction.
The quoted member name agrees with the original and differs from
the copied name.

Propositional advances from 235:18 to 259:18. Which part of the
lambda argument is still withheld? No new file is credited.

See the [control measurements](../bench/history/2026_12_23_reduced_module_arguments/README.md).
