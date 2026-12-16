# Closed notation after a same-level prefix

On Apple arm64 with OxCaml 5.4.0+ox, compare production code at
`89c33cc7` with the mixfix change based on `96119539` (only documentation
intervened). Use the pinned equality project
`efb85fca746f2164fd345c0ef3345f0167980d3f`. Each fresh native process
checks `src/Integer/Basics.agda` under `/usr/bin/time -lp` with
`check --jobs 1 --eval-mode reference --diagnostics compact --include <src>`.
All runs produced byte-identical stdout for 313 definitions and the same
warning about a hidden module.

| Run | Wall seconds | User seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 4.20 | 1.50 | 145,588,224 | 15,146,117,746 |
| After | 4.78 | 1.52 | 146,407,424 | 15,149,449,366 |
| After | 3.65 | 1.51 | 146,423,808 | 15,149,669,816 |
| Before | 4.67 | 1.60 | 145,342,464 | 15,147,440,873 |

Mean retired instructions rose 0.018% and peak RSS rose 816 KiB.
Concurrent builds make the wall times unsuitable for a speed claim.

The original Groupoid module checked 382 definitions under reference,
cached, native and projection modes. Agda 2.8.0 accepted the module and
double-checked the colocated proof. Ag2O checked 56 definitions of that
specification. Four positive and two malformed reductions agreed across
the oracle and the four modes. Native mixfix, notation, joined, operators,
notations and the lint alias passed.
