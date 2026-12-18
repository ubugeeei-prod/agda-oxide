# Start a section at a joined leading hole

A token such as `_⊢_®[` opens a section at the first delimiter.
Expanding its leading hole into a dummy argument allowed the enclosing
application to consume that argument and made the notation compete
with an enclosing equality. Use the same opening as a separate leading
section and keep markers for the internal holes.

The mixfix tests cover an argument after a function and a tighter
infix, as well as the existing incomplete section. The reduced equality
agrees with Agda 2.8.0 with double checking. MLTT's soundness LogRel
module moves from a parse error at line 39 to a type error at line 264.

See the [control measurements](../bench/history/2026_12_18_joined_leading_section/README.md).
