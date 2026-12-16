# Eta-expanded field arguments in pattern inversion

Compare `6a966497` and its projection change on Apple arm64 with OxCaml
5.4.0+ox. Each fresh native process checked `src/Groupoid.agda` in the
pinned equality project `efb85fca746f2164fd345c0ef3345f0167980d3f` using
`/usr/bin/time -lp` and
`check --jobs 1 --eval-mode reference --diagnostics compact --include <src>`.
All four runs produced byte-identical stdout for 382 definitions.

| Run | Wall seconds | User seconds | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 1.42 | 1.40 | 157,532,160 | 15,864,415,126 |
| After | 1.47 | 1.43 | 158,121,984 | 15,873,589,776 |
| After | 1.42 | 1.39 | 157,499,392 | 15,873,754,647 |
| Before | 1.44 | 1.40 | 158,089,216 | 15,867,289,767 |

Mean retired instructions rose 0.049% and peak RSS rose 32 KiB.
The tests observed 80 bytes across 100,000 pattern inversions on the
existing allocation workload.

The original `Equivalence.agda` now checks 751 definitions in reference,
cached, native and projection modes. Agda 2.8.0 accepted that module and
double-checked the colocated proof, which Ag2O checks with 12 definitions.
Two positive and two negative dot-projection cases agreed with Agda across
all four modes. The negatives use a different lambda operand and an
unavailable sibling field. Native rename, unify, elab, heads and the lint
alias passed.
