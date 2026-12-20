# 2874. Keep predicate calls when a module argument is constructed

The variable substitution in [2870](2870_explicit_member_predicates.md)
does not apply to a successor or a constructed lattice. In that case
the type of an explicit member was read back in full. This can erase
a call to a membership predicate, leaving its proof component unknown
when two inclusions are composed. It also unfolds the same lattice
proofs for multiple members when opening Join.

Use signature readback for non-projection members of parameterized
modules after substitution has failed. As for hidden members, only
lossy inference can retain calls, and escaping arguments restart normal
readback. Projection copies keep their own handling. How much of the
remaining work in the universal property belongs to settling the
constructed lattice itself? See the
[measurements](../bench/history/2026_12_20_constructed_section_arguments/README.md).
