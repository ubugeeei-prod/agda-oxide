# Keep notation classification with mixfix resolution

Select operator names and parts, construct sections and resolve
alternative readings in one private module. Keep the public argument
type, pattern checks, source positions and expression builders in
Operators. Call the notation helpers directly in partially applied
maps and expose their operations through the original interface.
The pinned compiler accepted both directions of module inclusion.
The largest implementation has 609 lines.

Register the notation cases in the same executable, preserving the
remaining pattern and literal cases. Compare all 25 registration
expressions with the compiler parser. They match in order. Native
operator and applied module traces match, including the late error on
a 300-operand chain and 3,000 generated module applications. The
larger test group has 436 lines.

Agda 2.8.0.2 checked the section model with double checking in safe
mode without K. The model proves insertion adds one operand and
removing it restores the written operands in order. The actual
position is capped at their length, as the insertion appends on
reaching the end of the list.

Compare 144 serialized results of `Check.run` including source bytes,
spans, diagnostics, warnings, declarations, debug messages, remaining
steps and evaluation and projection hits. Use 96 generated module
applications and six sources at default fuel and limits 0, 1, 10, 100,
1,000, 10,000 and 100,000. The 55 successes, 63 rejections and 26
resource failures match byte for byte. The
[paired measurements](../bench/history/2026_12_15_operator_notations/README.md)
include all six inputs and their allocation counts.
