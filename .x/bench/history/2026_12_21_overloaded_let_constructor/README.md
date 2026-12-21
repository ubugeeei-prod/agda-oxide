# Infer a bare constructor from uses of a local binding

A release at `c15d3820a` including this change and the refined
record argument change passed lint, 2,442 native cases and 30
module-system HIR cases. After moving the new source test to
the binder and do suite, lint and 850 targeted cases passed.
Across 19 small inputs all four evaluators agreed with Agda
2.8.0 with double checking. Eleven passed and eight failed,
including an unused ambiguity, conflicting uses, wrong arity
and an unsatisfied instance.

The [ABBA controls](controls.tsv) compare the release at
`73142ed6f` with the termination change (a) against that build
plus this change (b). A file with 240 qualified lets checked
485 definitions. Another failed at the same incorrect use.
Mean user time was 0.01 s throughout. Peak RSS changed from
21,577,728 to 21,610,496 bytes on acceptance and 21,741,568
to 21,708,800 on rejection.

Definition.Typed.Decidable.Internal passed the local bindings
at 2080 and 2116, reaching a callback mismatch at 2208:53.
That source remains outside the success count.
