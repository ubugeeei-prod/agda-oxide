# Link universes of inherited carriers in the same context

An implicit argument of equality can become a generalized carrier
through a second argument in the same context. In the opaque law
`rec m f x ≡ f x`, the type of `m` fixes the codomain of `f`. The
carrier inherited that type but its original universe hole remained
open and moved under the new telescope. This caused a spurious
missing signature error.

Use the existing outer sort comparison also when both occurrences
have the same depth. It requires the same metavariable, both full
context spines, small sorts and non-cumulative universes. Ordinary
conversion still checks the levels and charges the work. The law
checks in Agda 2.8.0 and in the generalization test. Both reject a
hole in place of its proof.

The generalization, declaration, instance, metavariable and
elaboration suites passed. Equality's Modality.Basics advances to
an unsolved argument at line 915. Both controls took slightly more
user CPU. The Equality control also used more peak memory.

See the [control measurements](../bench/history/2026_12_19_inherited_equality_levels/README.md).
