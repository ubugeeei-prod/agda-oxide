# Transport a constructor field over a pending index

In the list container proof the successor branch wraps a finite index
in `just`. Its type depends on the first projection of a recursive path.
Until that definition is installed, `Fin` cannot choose a clause.
Transport of the outer point still reduces by the checked constructor
telescope. The blocked family remains inside the field transport.

Extend the [rigid index rule](2344_rigid_transport.md) to a pending
definition only for a single field whose written domain directly names
a parameter. Retain the relevance, erasure and result head checks. A
live metavariable still suspends the entire transport.

Agda 2.8.0 with `--double-check` and the release checker agree on the
forward declaration and reject changing the payload. The release eval,
unify, instances and elaboration suites passed. Four modes check
the 18 definitions of `Data/List/Instances/Container.agda`. The
substitution control had equal mean CPU time. Both comparisons span
the concurrent intervening split change.

See the [control measurements](../bench/history/2026_12_19_pending_index_transport/README.md).
