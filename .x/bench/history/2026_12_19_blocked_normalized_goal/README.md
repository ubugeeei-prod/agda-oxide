# Blocking on a normalized goal

Run Numeric.Nat.Prime.FundamentalTheorem in eight fresh release
processes with one worker in reference mode. [Measurements](controls.tsv)
compare A at `70a785639` and B at `c820219fb` with the
[retry](../../../decisions/2697_blocked_normalized_goal.md).
All reported 26 definitions. A took 3.42–3.84 s with peak RSS
103,350,272 bytes. B took 3.42–3.67 s with peak RSS 103,383,040
bytes. The ranges overlap.

The native metaprogram (130), elaboration (151) and instance (149)
cases passed along with both differential checks. Numeric.Rational
advances to the multiplication proof at 91:29 and remains uncounted.
