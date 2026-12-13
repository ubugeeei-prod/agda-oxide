# Point clauses in local path proofs

In Cubical's FiniteMultiset, removing an element tests equality at the
head. The proof on the commutation path splits on the same test in a
local lemma. Its endpoint still calls the function being defined.
Agda 2.8.0's termination trace (`-v term:30`) shows the earlier point
clause's with-function applied to the result of the local split.

During a direct, unindexed path split, lend the completed branches to
local with-abstraction. Restore the previous split on every exit.
When an endpoint selects an earlier point, substitute the fields into
its generated helper call before abstracting the test. Require the
original arity, matching datatype and field count, variable aliases
and the recorded parent of the helper. Leave the owner uninstalled.

Agda.Termination.TermCheck extracts function arguments through
`argsFromElims`, which takes the interval argument of an IApply. agx
also visits both stored endpoints. Keep that check. On a known point
use the edge to the selected helper, including in a constructor inferred
by composition inside a with-clause. Reading back such a value may have
already evaluated the local path at an endpoint. Keep visiting all
original arguments. Only forwarded variables contribute size evidence.
A recursive helper argument, another split, an index refinement or an
unknown scrutinee keeps the ordinary call. Explicit recursion in the
local lemma still has to decrease.

The [checks](../bench/history/2026_12_13_finite_multiset/README.md)
cover direct and inlined applications, ordinary hidden arguments and
nondecreasing recursive calls. The comparison is executable evidence.
More general nested point splits remain open.
