# Check a lone definition only when it mentions itself

Agda's `RecCheck` termination-checks a definition only when one of its
clauses mentions a function of its own strongly connected component.
A group of one function was treated as cyclic, so whenever its clauses
held a metavariable the size-change walk ran. The walk expanded every
callee of the clause and recorded no call.

Scan a lone function the same way the multi-function path scans each
member: its type and clauses, with solved and instance metavariables
instantiated. The function is cyclic only when the scan finds itself.

In agda-categories `Categories.Category.Complete.Properties.SolutionSet`,
the 72-line prefix ending at `prop` retired 191.2 billion instructions
before and 181.4 billion after (reference mode, both builds run in
parallel under the same load). The 64-line prefix fell from 19.8 to
19.5 billion. The elaboration test aliases passed. The remaining cost
of `prop` is elaboration of compositions with `equalizer.arr`, which
is still being investigated.
