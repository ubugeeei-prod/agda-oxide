# Split a field under a square and a line

[The nested pushout](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Pi4S3/S3PushoutIso.agda#L314)
splits a wedge inside a push while matching surf in a separate
argument. The [two-coordinate bound](2364_exposed_path_faces.md)
refused the split before checking the wedge.

Admit three outstanding coordinates. Each must still occur in
an exposed argument and have no abstracted boundary. Keep the
original restrictions on accessible arguments and erased mode.
The existing clause check substitutes both endpoints of each axis.
Four earlier coordinates still block another split.

The [witness proof](../../agda-oxide/semantics/elab/constraints/indices.agda)
combines three successful searches. The executable comparisons
against Agda 2.8.0 and all four modes cover three valid functions
and six rejected variants, including a missing corner. S3PushoutIso
advances to a type mismatch in coh-lem at line 360 and remains
outside the count. See [measurements](../bench/history/2026_12_17_square_line_fields/README.md).
