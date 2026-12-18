# Resolving instances in proof indices

An explicit macro operand can depend on an instance in an earlier
argument even when the proof is indexed by a datatype other than
equality. Apply the existing pre-tactic resolution at this boundary.
Keep the exclusions for captured operands, speculative checking and
active rewriting.

The test inspects the argument list of an indexed proof after an
instance projection. Agda 2.8.0 with double checking and the native
checker accept a zero index and reject its successor. In modLessAux
the overloaded zero now reduces, leaving a separate issue with the
syntax of the refined arguments.

See the [control measurements](../bench/history/2026_12_18_proof_index_instance/README.md).
