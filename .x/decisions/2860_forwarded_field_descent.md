# Preserve the receiver of reexported record fields

A direct call through a field reexported by two applied modules lost
the receiver in the size-change comparison. The corresponding local
open already preserved it. In Graded Type Theory the copied field is
`_⊩ₗId_.⊩Ty` in the identity case of `irrelevanceEqT`.

Use the recorded receiver position of the copy. Follow the chain only
when each unsealed link still projects the same field and has not bound
the receiver. Check the original field for relevance and inductivity.
Use the ordinary projection comparison, which adds no descent. A real
constructor split must still account for the decrease.

Agda 2.8.0 with double checking accepts the direct projection under
`--safe --without-K` and rejects both a rebuilt parent and a constructed
receiver that returns the parent. The termination suite now agrees,
including the differential check. On the pinned Irrelevance module
the first diagnostic moved from `irrelevanceEq` at line 65 to
`irrelevanceTerm` at line 167. Agda accepts the module. It remains
outside the success count.

See the [control measurements](../bench/history/2026_12_20_forwarded_field_descent/README.md).
