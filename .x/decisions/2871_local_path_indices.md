# 2871. Keep indices in local path signatures

The pair argument of χunique in Cubical's ZariskiLattice.UniversalProperty
contains a lattice homomorphism. Inspecting that domain for pending
metavariables unfolded its implementation. Closing the nested uniqHelper
over the two pattern fields repeated the work.

Use signature quotation both to schedule a local path clause and to
close the types of defined slots, as for bound slots. In lossy mode a
call and its arguments can represent an in-scope index. The scheduling
test still inspects those arguments. Capture, rewriting and escaping
variables retain the ordinary quotation fallback. The values of slots,
field checks, final obligations and path boundaries are unchanged.

The file now reaches the body of uniqHelper. Checking for unsolved
parts of a solution during settlement still exhausts the budget.
Can we bound this search for record fields without losing a retry? See the
[measurements](../bench/history/2026_12_20_local_path_indices/README.md).
