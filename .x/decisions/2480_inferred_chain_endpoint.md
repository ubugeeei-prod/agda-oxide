# Preserving an inferred equality endpoint

For a reasoning step with implicit y and z, a continuation of type
y ≡ z can infer y from its checked result. Preserve that written endpoint
when the next argument needs x ≡ y, the shared slot is a solved meta
and conversion confirms the replacement. An explicitly written endpoint
keeps its own syntax.

The native checker and Agda 2.8.0 distinguish id n from n in the
reduced chain, including an explicitly supplied y. The 106 macro tests
and the differential pass. The original by-cong invocation now reaches
an unresolved trial constraint on line 107 of Numeric.Nat.GCD.Extended.

See the [control measurements](../bench/history/2026_12_18_inferred_chain_endpoint/README.md).
