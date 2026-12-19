# 2727. Proof macros on the left of a path composition

When checking two explicit arguments against a path goal in cubical
mode, keep planning past an instance binder if the first argument
is a proof macro. The second proof and the result can then supply
the missing relations before the macro inspects its input. The
instance and both proofs still have to check.

A binary composition of Boolean paths now agrees with Agda 2.8.0.
Both reject a macro returning a path at the other Boolean. In
Meta.Regularity this exposes a separate restriction on reflected
transport. See the
[control](../bench/history/2026_12_19_binary_path_macros/README.md).
