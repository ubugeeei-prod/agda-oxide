# Rule out instance carriers that need too many constructor fields

The two Wk instances in STLCSubst.Soundness end in Exp, but the
function carrier would need another field after the argument in `v 0`.
Track explicit domains while opening a trial result. Count explicit
written operands as well and reject a head only if no candidate for the
datatype has enough fields. Ignore hidden operands in the lower bound.
The trial leaves selection and operand checks to ordinary elaboration.

Agda and agda-oxide accept the reduced example with Exp and Nat → Exp
carriers and leave the Exp versus Ne choice ambiguous. The pinned file
advances from line 94 to the rewrite on line 204.

See the [control measurements](../bench/history/2026_12_18_instance_constructor_arity/README.md).
