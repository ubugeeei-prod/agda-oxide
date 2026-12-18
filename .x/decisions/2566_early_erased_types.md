# Respect erasure when checking a type before the proof

An application returning a function can need the written type operands
before checking a later proof. This path checked them in the surrounding
mode even for an `@0` binder. Use the same scoped compile-time check as
the ordinary application path. Restore the mode before the next operand.

Agda 2.8.0 and the release build accept the example with two erased
carriers. Both reject the second occurrence of the erased local if only
the first binder is erased. Equality's `Accessibility.agda` now passes
all four evaluation modes with the default limits.

With other checks running the control mean increased from 0.8325 to
0.9475 seconds, including one 1.32 second sample. Repeating without those
checks gave 0.7750 and 0.7775 seconds with identical peak RSS.

See the [control measurements](../bench/history/2026_12_19_early_erased_types/README.md).
