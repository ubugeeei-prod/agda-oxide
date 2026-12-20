# Match an indexed witness inside a dependent pair

A constructor index can select a head several tails into a pair. Follow
only canonical, relevant projections on eta pairs. Derive each tail type
from the current prefix, check the constructor result at the selected
domain and rebuild the record outward, leaving the remaining fields intact.

The witness and its free variables' types may depend on earlier heads.
Exclude only those from the dependency search. The target itself, later
fields, other slots and the entire tail must still participate.

Agda 2.8 with double checking and the release checker accept the indexed
witness example and reject identifying the unrelated natural numbers.
The focused suites passed, including 90 index cases and 14 context cases.
The pinned symmetry proof now matches both constructors at line 244.
An underscore at line 245 remains unsolved and the file is not counted.

See the [control measurements](../bench/history/2026_12_21_dependent_tail_indices/README.md).
