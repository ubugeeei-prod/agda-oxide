# Wait for a decoded domain after a variable pattern

The next proof in Equality's More.Examples introduces an assumption
before it matches on the interpretation of a code. The [first
domain check](2837_decoded_pattern_domains.md) cannot see this split.

Use the same blocker test in the existing scan over explicit binders.
Only the first split after variables is eligible. Keep the ordinary
coverage check and the forced replay when inference stops progressing.

The earlier build rejects the reduced proof at its second pattern.
Agda 2.8.0 with double checking and the new checker accept it. The
regression keeps both a variable-only proof and the rejected unit
interpretation. This change records no new module successes.

See the [control measurements](../bench/history/2026_12_20_later_decoded_domains/README.md).
