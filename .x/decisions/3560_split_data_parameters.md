# Retain completed calls inside data parameters at a split

Splitting a decidable proposition in the examples of
TypeTopology.ADecidableQuantificationOverTheNaturals forced the
entire representation of the natural 17 in the conatural numbers.
The result type is a sum. Its left parameter mentions an equality
at the embedded point. Reading this parameter back in full and
then evaluating it again duplicated a shared term.

Use the existing completed-call readback for parameters of a
completed non-record datatype without indices. Re-evaluate the
arguments in the refined environment. Keep the restrictions on
macros and unfolding from the top-level binder case. The earlier
unrestricted change [altered observable results](3291_restore_split_readback.md).

A checked sum over a tree family now splits within 6,500 steps
in all four modes. The old reference checker ran out at 42,000.
An earlier test placed the split immediately after the datatype
declaration, outside the completed prefix. Introduce a value for
the zero case first. Reject using that value at a successor, as
Agda 2.8.0 does. The test covers both the large unchanged argument
and the smaller dependent substitution.

The pinned module now checks 52 definitions. Its dependent
continuity results still require a separate Cantor search proof.

See the [control measurements](../bench/history/2026_12_22_split_data_parameters/README.md).
