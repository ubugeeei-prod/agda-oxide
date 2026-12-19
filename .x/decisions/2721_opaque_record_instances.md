# 2721. Opaque instances in record modules

When an instance block contains a single opaque block of signatures,
clauses and pragmas, the checked declarations still register under the
record module telescope. Let registration decide explicit argument and
wrong result warnings just as for ordinary members. Sealing affects
unfolding. Other nested shapes retain their existing warning checks.

Agda 2.8.0 accepts the closed result with warnings as errors and rejects
both the explicit argument and variable result with exit 42. The
release checker agrees on both warning names. See the
[control](../bench/history/2026_12_19_opaque_record_instances/README.md).
