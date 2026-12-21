# Retry aligned level arguments at declaration boundaries

Agda 2.8.0 with `--lossy-unification` can infer the missing
level in `Box (?a ⊔ b ⊔ c)` against `Box (a ⊔ b ⊔ c)`. It leaves
the corresponding equation between sorts unsolved. Only try an
aligned pair in an unguarded argument equation in this mode,
outside cubical checking, rewriting and operand capture.

An eager trial broke the triangle inequality in Unimath's
`metric-spaces.metrics` at 108:9. Instead wait until the sealed
signature must stand alone or the declaration has exhausted
ordinary inference. Include the signature ranges owned by a
definition. Limit the trial to one open slot in a join of at most
three unshifted atoms. Recheck the original equation without
solving before committing, leaving the queue for normal retry.

The focused declaration suite passed 100 cases and the meta suite
passed 170. The new examples exercise abstract and ordinary
signatures and reject permuted operands, direct sorts and inference
without the flag. In Agda Unimath the interval image proof now
passes 240:3 and 289:9 and checks all 15 definitions. Can a wider
join be supported without guessing when operands are reordered?

See the [control measurements](../bench/history/2026_12_21_aligned_level_arguments/README.md).
