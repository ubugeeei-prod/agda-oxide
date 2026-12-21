# 3370. Refine a record index using an earlier second projection

When unifying the indices of a constructor pattern, the
first field of a flexible pair may equal the second field
of an earlier pair from a different record. Let the existing
projection solver check the field type and dependency order.
Require visible, live fields on both completed parameterized
eta records. Leave rewriting, faces, capture and sealed
definitions on the existing path.

Can the remaining qualified constructor in a let be checked
against the inferred type of the value? See the
[measurements](../bench/history/2026_12_21_earlier_second_projection/README.md).
