# Explicit unrestricted binder quantities

On Apple arm64 with OxCaml 5.4.0+ox, compare `5452ba7e` and the same
source with grouped binder quantities. Each fresh native process checks
`equality/src/H-level.agda` from revision
`efb85fca746f2164fd345c0ef3345f0167980d3f` using `check --jobs 1
--eval-mode reference --diagnostics compact --include <src>` under
`/usr/bin/time -lp`. The four processes produced byte-identical stdout
and checked 344 definitions.

| Run | Wall seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| Before | 1.33 | 142,786,560 | 14,979,288,138 |
| After | 1.32 | 142,671,872 | 14,982,751,393 |
| After | 1.32 | 142,721,024 | 14,970,975,681 |
| Before | 1.34 | 142,639,104 | 14,969,966,805 |

Mean retired instructions increased 0.015%. Peak RSS fell 64 KiB.
These small differences do not establish a performance improvement.

Agda 2.8.0 double-checked the proof in `expression_binders.agda`. Ag2O
checked 19 definitions. Fifteen binder controls agreed in reference,
cached, native and projection modes, including conflicting annotations
and errors in both directions under fatal warnings. Native grammar,
concrete, parse, warning triggers, expression, elab, operators,
telescopes, notations and lint passed.

The original Bijection module advanced from a syntax error at 286:15 to
the erased codomain at 510:26. The latter needs the independent scope
fix in `93682d3b`.
