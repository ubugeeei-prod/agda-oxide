# Normalized types of opaque arguments

On the release build at fd47cdfb7 and with the reflection changes,
[ABBA pairs](controls.tsv) checked Numeric.Nat.GCD.Properties twice
per build per group, with 77 definitions each. Mean user CPU time
was 2.563 s for A and 2.520 s for B. Maximum RSS was 107,184,128
and 107,118,592 bytes. Other jobs were active.

All 130 prior Prelude paths, definition counts and both warnings
matched after sorting. Numeric.Nat.Prime advanced from line 219 to
line 244. It remains uncounted. The combined tree with c228eee63
passed the unification, metas, instances, expressions, quotation,
generalization, metaprograms and evaluation suites, including
the level, generalization and reflection differentials.
