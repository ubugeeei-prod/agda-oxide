# Check Nat.Binary in Equality

Selecting Nat.Binary as the root exercises the binary representation
and its imports, including [Nat.Wrapper](3678_equality_nat_wrapper.md).
The wrapper alone did not establish this result. Agda 2.8.0 accepted
the pinned module, and the four release evaluators agree on 1,356
definitions with default checking limits.

Add only this root. The remaining eight accepted Equality sources
include the Container family. How much of the work in its erasure
checks is repeated across fields?

See the [replay and cumulative inventory](../bench/history/2026_12_23_equality_nat_binary/README.md).
