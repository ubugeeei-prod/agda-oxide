# Partial maps with a hidden input

Apple arm64, OxCaml 5.4.0+ox, Dune native CLI. Compare `c2e0a19f` with
the partial map change using equality at
`efb85fca746f2164fd345c0ef3345f0167980d3f`. In a scratch copy of the
package take lines 1–1038 of `src/Equality.agda`, renaming the module
and file to `EqualityBase`. Preserve the package configuration and both
local imports. Each fresh process runs `check --diagnostics compact --jobs 1
--eval-mode reference --include <src> <src>/EqualityBase.agda` under
`/usr/bin/time -lp`. All four runs returned identical stdout, 328 checked
definitions and the same private open warning.

| Run | Wall seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| Before | 0.09 | 30,949,376 | 888,391,934 |
| After | 0.09 | 30,998,528 | 888,961,582 |
| After | 0.09 | 31,014,912 | 888,800,936 |
| Before | 0.09 | 31,047,680 | 887,882,747 |

Mean retired instructions rose 0.08%. Wall times were indistinguishable at
this resolution. For compatibility, extending the prefix to line 1501 as
`EqualityPrefix` checked 358 definitions in reference, cached, native and
projection modes. The original moved from line 1047 to line 1628. Agda
2.8.0 checked the full original with the package options and accepted the
colocated proof under `--no-libraries --double-check`. The two successful
and two mismatched reduced controls agreed with that oracle. The native
head order, head application, head operands, heads, expression and elab
suites and the lint alias passed.
