# 2334. Plan the last argument of a grouped eliminator

Agda accepts both `(rec d λ (x , p) → body) (source)` and
`rec d (λ (x , p) → body) (source)`. The former used to infer the
parenthesized prefix in isolation. Without the source's type, the
pair's second field could be mistaken for an ordinary function when
checking `p i`. The first failing use in Ring/Ideal/SurjectiveImage
was the left multiplication law at line 61.

Keep the resolved prefix and its last operand together in cubical mode.
Require an unshadowed global with no module prefix or macro, two plain
operands ending in a pattern lambda, and one final identifier or
parenthesized argument. After any implicit parameters the signature must
have three explicit binders with a function in the second position.
The ordinary application planner can then constrain the lambda's domain
before splitting the pair. No syntactic operand is dropped or reordered.

Agda 2.8.0 and all four evaluator modes agree on nine inputs including
two spellings of the source, a function result, wrong endpoints and an
attempt to apply a natural number. The two grouped forms failed on the
previous build. The four positive budget probes pass at 538 steps per
module and exhaust the Nat import at 537. Forced core, elaboration and
upstream fixture checks passed 3,108 cases across 698 reports. See the
[package checks and timings](../bench/history/2026_12_17_cubical_ideal_images/README.md).

Other argument shapes and local heads still use the ordinary grouping
rules. This leaves the lossless parse tree unchanged.
