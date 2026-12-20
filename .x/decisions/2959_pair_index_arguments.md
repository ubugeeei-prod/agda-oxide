# Keep both indices of a refined pair in scope

After matching a witness deep in a dependent pair, the first two
projections can remain independent. In Graded Type Theory's
`Definition/LogicalRelation/Properties/Symmetry.agda` at 244, an
implicit argument needed the second index, but its fresh metavariable
only received the first one.

Pass the surviving head of the inner pair to a fresh typed metavariable
when the tail has become a constructor. Require the same relevant eta
pair constructor and exact projection names, positions and owner. Keep
the capture and rewriting exclusions. Leave generalization and existing
argument lists unchanged.

The reduced example checks with Agda 2.8.0 under `--safe --without-K
--double-check`. Test implicit reflexivity at the inner index and keep
the mismatched endpoint rejection. The reference checker now accepts
all 1,999 definitions of Symmetry. Check all four modes separately
before recording coverage.

See the [control measurements](../bench/history/2026_12_21_pair_index_arguments/README.md).
