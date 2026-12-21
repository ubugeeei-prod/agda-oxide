# Wait for non-eta pattern domains in nested arguments

A nested argument such as `wrap (apply (λ ([ x ]) → [ x ]))`
can be checked while the domain of the lambda is still flexible.
The enclosing result determines it. A non-eta record with a
pattern directive permits projections once that type is known.

For a single such constructor, postpone the lambda while the
domain is open. Replay the ordinary pattern checks when it becomes
known. Keep the motive rule and the ban on inferring a non-eta
record from its constructor pattern. No eta law is introduced.

Agda 2.8 and the changed checker accept the nested argument and
reject a missing pattern directive or an open body. Both also
reject an application where the result never fixes the domain.
Equality's `Erased/Level-2` advances from the pattern at 700:40
to an unsolved argument at 700:15 and remains uncounted.

See the [control measurements](../bench/history/2026_12_21_non_eta_pattern_domains/README.md).
