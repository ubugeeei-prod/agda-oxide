# 1530. Forward compound operands through an INLINE eta expansion

Agda 2.8.0 with `--safe --without-K` accepts the recursive field
`Ds = apply (λ X → Box X) (Box D)`. At `5d7bcf076` the [alias
rule](1516_inline_lambda_positivity.md) covered a bare `D`. A compound
operand still acquired mixed polarity as an argument to an unknown
function. All four Ag2O evaluators rejected the field.

After [INLINE forwarding](0870_inline_application_positivity.md) exposes
`λ X → F X` for a global `F`, continue scanning the original arguments
at `F`. The global cannot depend on the binder and the operand occurs
exactly once. Preserve trailing and pending eta arguments. Charge the
three visits to the lambda, application and variable. No substitution
tree is built. Compound operands under a lambda that duplicates its
binder still use the conservative rule.

The [tests](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml) cover
both operand orders. Agda and all four evaluators accept the nested box
and reject a negative parameter at either layer with the corresponding
argument order. Both a trailing negative argument and omission of INLINE
still cause rejection. Wrapping `Box D` once, eight times and 32 times
took 70, 259 and 907 steps respectively. The test replays the exact
32-layer budget and requires `Resource` one step below it.

## Equal-output measurements

On Darwin arm64, OxCaml 5.4.0+ox, alternate five process pairs using
reference `Check.run` on the same source 1,000 times after 20 warmups.
The bare input is the earlier `apply (λ X → Box X) D` regression with
the test prelude. For the nested input, use the budget test with an
empty `Unit` declared before `D` and `Box (Box (Box Unit))` at the centre.
Both builds returned 11 declarations in 730 steps and seven declarations
in 913 steps respectively.

| Input and build | Allocated bytes per batch | CPU ms per batch |
| --- | ---: | --- |
| Bare, 5d7bcf076 | 1,243,328,080 | 523.748, 448.475, 444.515, 461.517, 464.338 |
| Bare, forwarded | 1,243,168,080 | 470.296, 467.337, 444.752, 472.413, 459.489 |
| Nested, 5d7bcf076 | 661,448,080 | 172.106, 165.503, 165.847, 169.822, 167.514 |
| Nested, forwarded | 650,952,080 | 166.245, 175.265, 167.711, 170.001, 168.929 |

Median CPU time rose 1.26% and 0.84%. In five further alternating pairs
measured by `/usr/bin/time -lp` across both inputs, median instructions
fell from 8,313,713,029 to 8,293,409,158 and median peak memory rose
from 15,810,944 to 15,843,712 bytes.
