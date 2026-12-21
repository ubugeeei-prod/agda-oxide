# Settle guarded function components with their owner

In Agda Unimath the lower bound proof for limits of real sequences
stopped at 185:25. All four evaluator modes on `0c4d5034d` plus
this change checked 14 definitions. The reference run used 57.87 s
user and 2,866,429,952 bytes peak RSS. Ordinary Agda 2.8.0 accepted
the pinned file in 24.10 s.

On `f376374b5` plus this change, lint and 1,548 named tests passed.
[Reduced cases](probes.tsv) agree across all modes. Five positive
and five negative results match Agda 2.8.0 with double checking.
Two valid variants using the equality constructor directly instead
of a typed lemma still have an unsolved implicit argument. The new
test checks reduction and rejects a wrong proof, application of a
number and an unresolved hole.

[Two ABBA series](controls.tsv) use 160 independent eliminations
with an explicit result sort and a nested pattern in do notation.
Both the release at `f376374b5` (fa140n) and this change (lm141n)
checked 487 definitions in 0.02 s user per run. Maximum RSS changed
from 28,131,328 to 28,147,712 bytes.
