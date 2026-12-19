# Track both endpoint faces through joins and meets

The [endpoint check](../../../decisions/2834_endpoint_meets.md) takes a five-definition example from a
boundary error on a795578a8 to success in all four release modes.
Agda 2.8.0 and the four modes reject substituting a distinct element.
The unit test covers both mixed operations and still rejects an
unrelated coordinate or an over-budget tree. PinSn fails at 271.
No new file is counted.

[Eight fresh release controls](controls.tsv) checked 86 definitions of
f92da774d Cubical/HITs/S1/Base.agda in single-job reference mode.
Mean user time was 2.4625 seconds on a795578a8 (A) and 2.365 (B).
Peak RSS increased from 303366144 to 303808512 bytes. Run five
was slower than the other A runs.
