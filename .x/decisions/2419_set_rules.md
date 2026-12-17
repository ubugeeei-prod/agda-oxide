# Check rewrite patterns by sort under --prop

The option guard in [0567](0567_rewrite_rules.md) rejected even a
first-order type decoder such as Calf.CBPV's meta⁺/decode. Agda 2.8.0
with --double-check accepted both Calf.CBPV and a standalone decoder
whose application reduces to Nat by reflexivity.

Check the rule telescope, relation target, applied domains and results
in the rule context. Under --prop require a known Set sort at each of
these boundaries. Keep the existing refusal of irrelevant arguments and
of Cubical rewriting. This is deliberately conservative for unknown
sorts and proof arguments. The expression of a rule can mention Prop
without requiring the matcher to distinguish proofs.

The rewriting suite covers a type decoder, a quantified proof and a
fixed proof argument. The [controls](../bench/history/2026_12_17_set_rules/README.md)
cover the existing option path. Calf.CBPV next stops on the function
pattern in bind/η. No package count changes at this step.
