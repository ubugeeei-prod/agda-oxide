# Invert a variable applied to the fresh binder

In Equality's Modality.Basics, the inverse of the map from
Modality-for to its dependent pair must recover the last function
field. The equation supplies one of its variables P as λ x → P x.
Pattern inversion recognized an expanded projection but left an
expanded variable unsolved.

Use the same explicit, relevant binder and literal final argument
as for projections. Require a positive index and a bare rigid value
in the captured slot. Charge the lookup and defer to the existing
overlap and repetition checks. Reject altered arguments, erased
binders, irrelevant binders and overlap with a projected receiver.

The [reduced example](../bench/history/2026_12_21_eta_variable_arguments/README.md#inverse)
fails with an unsolved implicit argument before this change. Agda
2.8.0 with double checking and the updated checker accept it and
reject replacing P x with P (P x). The inversion allocation test
reported 80 bytes over 100,000 iterations. The package itself still
requires work on the checking budget.

See the [control measurements](../bench/history/2026_12_21_eta_variable_arguments/README.md).
