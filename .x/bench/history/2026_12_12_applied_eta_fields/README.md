# Pruning applied fields of eta records

Compare `26dcda41` against [the solver change](../../decisions/0813_applied_eta_fields.md)
with the pinned OxCaml 5.4.0+ox development build on macOS arm64.
Alternate order across ten pairs of fresh `agx check --jobs 1` processes.
Discard the warm-up pair. The table gives medians from `/usr/bin/time -lp`.

| Workload | Repeats | Definitions per file | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Applicative law with explicit continuation | 3 | 8 | 0.59 → 0.58 | 0.57 → 0.56 | 32,276,480 → 32,227,328 |
| Original `core/unify.agda` | 4 | 826 | 0.19 → 0.20 | 0.18 → 0.18 | 34,897,920 → 34,652,160 |

For each row pass the same path the listed number of times. Copy
`Haskell/Law/Applicative/FromMonad.agda` and its owning `base.agda-lib`
from pinned agda2hs, keeping their relative paths. Use the original
`lib/base` as an include directory. Replace `o >>= _` on line 51 with
`o >>= (λ g → u >>= (λ x → return (g x)))` so both builds succeed.
For the other row use `--safe` and the original proof from `26dcda41`.
Outputs match for both rows. The original proof's wall median increased
by 0.01 s. These measurements cover the surrounding workload. They
exclude the newly solved obligations, which fail on the baseline.
