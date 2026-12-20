# 3074. Recheck discarded captures of reduced record fields

A checked field may already have reduced to an application of its
helper when a tactic quotes it. Apply the [projected argument check](2573_withheld_projection_spines.md)
to a defined function with a leading binder and a supplied argument.
Keep the result opaque. Neither its readback nor the value evaluated
from that syntax may contain a stand-in. Preserve the original
rejection when normalising or when an argument still refers to one.

Why do the reflexive terms on line 478 of Sigma-cong disagree? See the
[measurements](../bench/history/2026_12_21_reduced_field_quotations/README.md).
