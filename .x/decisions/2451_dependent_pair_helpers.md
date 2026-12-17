# Checking local pair patterns against a dependent result

In the HoTT-UF proof that subgroup equality is proposition valued, a
local function rearranges a nested dependent pair. Inferring the helper
before its use fixes the type of the last component to a projection of
the input. Its expected family instead varies with the output pair.

For a local definition under deferred type checking, queue an unannotated
explicit pattern lambda with the existing typed obligation. Its use can
then supply the telescope before the split. Preserve the captured scope
and leave ordinary let bindings and declared signatures on their existing
paths. Forced checking still discharges the body and termination checks.

Agda 2.8.0 with double checking and all four modes agree on nine probes.
The returned equality, index and evidence matter. An unresolved proof,
a missing name and recursion on the reconstructed pair all fail.
Definitions, expressions, binders, metas, unification and declarations
passed 734 cases including the differential suites.

See the [control measurements](../bench/history/2026_12_18_dependent_pair_helpers/README.md).
