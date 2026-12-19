# Keep private signatures inside their instance block

The propositional truncation map uses a private H-Level witness
to implement its public instances. Permit signatures and clauses
alongside modules inside a private block of a nonlocal instance block.
Retain the private block for elaboration. It shares the instance
nesting but controls which names are exported. Keep the local let
restriction and other declaration restrictions.

Agda 2.8.0 and the revised checker accept a public proof using a
private sibling. Both reject qualified lookup of the hidden name and
implicit search for that instance outside the module. The map module
passed in all four modes. Peak resident size rose by 64 KiB on
substitution.

See the [control measurements](../bench/history/2026_12_19_private_instance_members/README.md).
