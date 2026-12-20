# Infer the instance domain of a composed map

A reduced example from Graded Type Theory's
`Substitution/Introductions/Pi-Sigma.agda` at 525:32 uses
`map (λ ok → ok ⦃ inc = included ⦄) id ∘ prev`. The previous
checker tried to apply an unknown type. The changed checker verifies
eight definitions. Both it and Agda 2.8.0 with double checking reject a
natural supplied as the instance and an invalid argument name. The
latter produces a function type diagnostic here and a named argument
diagnostic upstream. This reduced example contributes no package count.

The lint audit and 1,652 named tests passed, including all four modes
at the rigid partial call step boundary. The [alternating runs](controls.tsv)
compare the pinned release checker through a313a8bb5 (A) with this
change (B). Each invocation used one job in reference mode on
Equality's `src/Function-universe.agda` and checked 1,495 definitions.
Mean user time was 3.563 and 3.523 s respectively. Peak RSS was
278,740,992 and 277,364,736 bytes.
