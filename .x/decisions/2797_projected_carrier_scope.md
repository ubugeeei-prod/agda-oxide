# Infer a generalized carrier through an applied projection

In Equality's `Modality.Basics`, the variable `x` in `◯×⁻¹-ηʳ`
has a carrier inferred under the later binder `y`. The postponed equation
relates the outer carrier to a record field applied to a fresh type
argument. Keeping `y` in that argument blocked the carrier assignment
and left the opaque signature incomplete.

Use the unifier's record projection and rigidity checks to restrict
the fresh argument to the outer scope. Retry the original equation
before collecting inherited parameters. Skip guarded constraints,
rewriting and operand capture. A written variable remains independent.

Agda 2.8.0 with double checking and the native regression both accept
the reduced law at `{B} {A} {x} {y}` and reject swapping the two carriers.
The pinned module advances from line 1410 to a level mismatch at line
1566. It remains outside the recorded successes.

See the [control measurements](../bench/history/2026_12_19_projected_carrier_scope/README.md).
