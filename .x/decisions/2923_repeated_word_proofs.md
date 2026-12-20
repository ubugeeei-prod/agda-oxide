# 2923. Reflect dependent products and reduce repeated word proofs

Tactic.J first needs the original dependent product of a partially
applied definition. Substitute rigid variables and datatype applications
under the remaining binders. Check conversion against the inferred
type before reflecting it.

The tactic then compares the same private name word twice. No concrete
number is needed. Inspect only the checked recursion on the two natural
numbers. Require reflexivity at zero and a successor step that applies a
reflexivity-preserving map to the proof at the two predecessors. Require
identical projections of the same name for both conversions and both
endpoints. Leave opaque steps and unrecognized trees blocked.

The focused tests passed 1,299 cases. The local induction establishes
the diagonal lemma. The native tests check the primitive and reject an
opaque successor step and incorrect binder indices. Can other checked
maps be recognized without revealing the private words? See the
[measurements](../bench/history/2026_12_21_repeated_word_proofs/README.md).
