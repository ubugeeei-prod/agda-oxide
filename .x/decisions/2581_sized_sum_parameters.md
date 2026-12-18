# Compare sized arguments under strictly positive parameters

Equality's Colist proof for cycle eliminates a sum of two proofs
at a smaller size. One branch builds a larger proof with a constructor.
The other can pass its smaller proof directly to the right injection.

Use the existing field polarity calculation when comparing applications
of the same type former in sized code. It recognizes strictly positive
type parameters without later dependencies. Keep the cached polarities
unchanged. This suffices for a nondependent eliminator.

The dependent eliminator checks its branches at a motive applied to
each injection. Comparing a branch against that open application can
leave an equality that later identifies the two sizes. When checking
against a function in sized code, let the result determine the motive
before checking a branch whose result is an open family applied to a
constructor. The branch can then use ordinary size subtyping.

Agda 2.8.0 and the release checker accept the widening sum and the
reduced eliminator. They reject reversing the size direction and
widening through a negative occurrence. All 41 size cases and the
differential passed. The 34 Codata/Sized files retained their counts.
An alternate nondependent example using an explicit lambda in place
of composition still fails on a size bound. No such failure is counted.

See [Colist and the controls](../bench/history/2026_12_19_equality_colist/README.md).
