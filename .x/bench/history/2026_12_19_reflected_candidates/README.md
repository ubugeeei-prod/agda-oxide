# Inspecting instance candidates

[Eight fresh reference checks](controls.tsv) of Numeric.Rational.Properties
with one worker and default budgets gave 38 definitions each.
A at `a129dd02f` and B at `68fb8f297` with the
[reflection changes](../../../decisions/2702_reflected_candidates.md)
took 4.010 and 3.965 s mean user CPU time with peak RSS of
104,202,240 and 104,415,232 bytes. Background checks ran concurrently.

Metaprogram (133), instance (150), elaboration (151), expression (161)
and both differential tests passed. Neither the speculative query
nor the projection probe adds a package path.
