# 1909. Recognize required delimiters in nested syntax

Prelude's Tactic.Nat.NF nests a comparison inside another comparison.
Each occurrence needs less, equal and greater. All three names also denote
constructors. Six such occurrences exceeded our four-name search bound.

Keep that bound. Before rejecting a larger expression, try one linear
classification with every shared name treated as a delimiter. Only count
fixed, unambiguous heads with no implicit atom boundaries. A shared name
must occur exclusively as a tail in the candidate notations. If the heads
require exactly as many delimiter tokens as are available, making any of
those tokens an operand would leave a head short. Run the ordinary parser
once to check spelling, order, holes and precedence. Charge a step per
token and per candidate inspected. Keep the separate constructor bound
and reject extra possible delimiters as before.

The reduced three-way selection computes 4 at the nested arm. Agda 2.8.0
and all four evaluators accept this proof and reject the claim that it
computes 5 and the input with exchanged delimiters. The two existing
excess-delimiter controls still fail. All 26 operator cases passed, and
the elaboration run reported 1,698 cases across 77 groups.

[Package replay and measurements](../bench/history/2026_12_15_nested_delimiters/README.md)
cover two new roots. The other four affected modules reach termination
checks or an unsupported TERMINATING pragma.
