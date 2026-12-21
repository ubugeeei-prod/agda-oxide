# Wait for the domains of anonymous endpoints

The opening operand in Equality's Modality.Zero contains two
functions of the form `λ _ _ _ → refl _`. Inferring each field
in isolation gives it a reflexive result. The consumer of the
pair requires a relation between its first two arguments.

When a lambda starts with two anonymous explicit binders without
annotations and the expected type is still flexible, use the
existing deferred lambda check. A later operand can supply the
telescope. If none does, the forced replay still checks the
original binders and body. Once the domain is known, the
ordinary typed comparison can use singleton eta. The natural
number variant must still fail.

This addresses the comparison on line 322 after the
[singleton family change](3342_singleton_family_argument.md).
The package measurement uses a separate run with all four modes.

See the [control measurements](../bench/history/2026_12_21_anonymous_endpoint_types/README.md).
