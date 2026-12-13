# Skip re-evaluation of datatype indices during termination checking

The [previous syntactic check](1120_termination_datatype_results.md) sees a
limited set of heads before instantiating a function's codomain.
In agda-unimath, a result can already be a semantic datatype application
after instantiation. Reading back a large index and substituting branch
variables into it cannot turn the head into another function binder.

Keep the clause, environment and parameters unchanged in this case.
The caller still visits the entire clause for calls. Restrict this step
to a known global datatype with rewriting and operand capture inactive.
Keep the existing quotation and evaluation for flexible heads, function
aliases and all other values.

The [measurements](../bench/history/2026_12_14_termination_indices/README.md)
use the original module and imports. An independent check used eight
mutual definitions. Under both Cubical and without-K, Agda 2.8.0 and
all four evaluators accepted the decreasing calls and rejected the
nondecreasing cycles for both Nat and function results. The native
termination suite passed 57 cases and one differential check.
