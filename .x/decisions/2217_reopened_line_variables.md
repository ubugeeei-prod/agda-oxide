# Reuse reopened variable bindings inside one lossy line

While checking the [GroupPath prefix](2213_lossy_image_quotation.md),
a stack sample of the baseline repeatedly reached `quote_line` from
the ordinary line builder in `transport_second`. The builder abstracts
each line of the dependent pair before it captures the base. Under
nested lambdas, otherwise identical applications see fresh lists of
bare variables in front of the same environment.

Apply the [sparse solution guard](1424_reopened_variables.md) to
completed reads during [lossy line quotation](1195_transport_readback.md).
A hit requires the same binder object, application body object and
opening level. At most eight corresponding cells can differ in identity.
Each such cell must already hold an uneliminated rigid variable at the
same nonnegative level. The rest of the environment must be shared.
No cell is forced to test this guard.

A single line read fixes the solution store and the fresh variable
used to open both closures. Rebuilding a matched environment prefix
supplies exactly the same variables in the same order. A completed
read therefore has the same image at this opening. The existing table
belongs to one read. Its size, start threshold and replacement policy
remain unchanged. Ordinary quotation, rewriting and operand capture
remain outside the optimization.

The native test opens two fresh copies of one application, then
changes its captured level. All four evaluator modes share the equal
images under lossy inference and preserve the distinct variable.
The same test requires separate openings under ordinary inference.
Existing collision tests still check code, binder, level and elimination
mismatches. The sparse solution model covers the environment argument.
It does not establish refinement of this particular reader.

The [comparison](../bench/history/2026_12_16_reopened_line_variables/README.md)
records lower instruction counts and the cost of sharing on a
completed prefix. The full module still exhausts its step budget.
How to avoid opening the larger system at each face remains open.
