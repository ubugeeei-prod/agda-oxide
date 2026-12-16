# 2200. Keep inferred levels in the signature telescope

A local function action may need an instance index before its next
binder is known. If ordinary resolution and shared constructor lookup
both wait, use the same written-level check as a projection. Only
explicitly declared levels can be frozen early. Keep the instance
obligation for checking after generalization.

A separate failure concerns an inferred dependency of a carrier. During
a signature retry the hidden level of A can be solved to an earlier
level created in that signature. Dropping both before widening remaining
holes produced a telescope of the form `{A : Set (?l A)}`. Inherit the
earlier representative with the existing scope and type checks before
freezing the remaining variables. Exclude frozen and known variables,
other sorts, nontrivial applications and levels outside the signature.

[Evidence](../bench/history/2026_12_16_signature_levels/README.md)
includes reduced endpoint and scope checks. The two changes move Mini
Univalence through lines 69 and 83. The complete module still fails at
the local opaque signature on line 140.
