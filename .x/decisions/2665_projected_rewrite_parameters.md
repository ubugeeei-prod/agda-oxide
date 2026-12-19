# Recover a field parameter from a rewrite receiver

Calf's dynamic array has a parameter for the stored value type. The
projection sees that parameter while checking its telescope. Evaluation
keeps only the receiver. Registering the parameter as a separate pattern
would therefore make the rule unusable.

## Decision

Extend the [stuck projection check](2664_projected_rewrite_receivers.md)
to a canonical non-eta field with one parameter written as a variable.
Instantiate the field type with that variable, then build just the
receiver pattern. The usual binding checks still require the receiver
to bind every variable used on the right. A concrete prefix could
select a subset of receivers, so keep refusing it.

## Evidence

Agda 2.8.0 and the release checker accept a stream observation that
returns its index and reject a proof returning a different argument.
A rule at zero cannot justify an arbitrary index. Agda accepts the
restricted rule at zero, while the checker still refuses to register it.
The [dynamic array replay](../bench/history/2026_12_19_calf_dynamic_array/README.md)
covers three parameterized observations and a control without parameters.
How to verify concrete prefixes or multiple parameters remains open.
