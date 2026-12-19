# Reordered reflection

[Eight fresh release runs](controls.tsv) of Numeric.Nat.Prime.FundamentalTheorem
with one worker in reference mode at A (`767843232`) and B (`bb7045aa3`
with [the change](../../../decisions/2698_reordered_reflection.md))
all returned 26 definitions. Mean user CPU time was 3.690 and
3.535 seconds respectively with identical peak RSS of 103,432,192
bytes. Concurrent package checks add noise.

Numeric.Rational passes the multiplication and reciprocal proofs
and stops at 142:36 in cong-ratio. It remains uncounted.
The native metaprogram (130), elaboration (151) and instance (149)
cases and both differential checks passed.
