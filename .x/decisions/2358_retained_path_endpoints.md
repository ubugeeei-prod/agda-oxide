# 2358. Preserve a checked call at a path endpoint

Restricting an interval coordinate substitutes the refined environment
into both the target and its expected endpoint. Ordinary readback of the
endpoint can expand an entire constructor tree before comparison sees
the named call on the other side.

Use the target's signature reader for the expected endpoint too. It
retains calls in lossy inference when operand capture and rewriting
are inactive. A discarded argument outside the current telescope still
triggers ordinary readback. Other modes retain their previous reader.
The restricted value is evaluated in the same context and applied to
the same later arguments. Both faces still have to pass conversion.
The SquareSplit obligations in clauses_proof_elimination.agda are unchanged.

Agda 2.8.0 accepts the depth-twelve example and rejects separate mutations
of the left and right endpoints. All four checker modes agree, with
byte-identical diagnostics across builds. A low budget returns Resource.
The [measurements](../bench/history/2026_12_17_retained_path_endpoints/README.md)
include the depth-six regression. Which other reductions expand the
cohomology ring laws before conversion remains open.
