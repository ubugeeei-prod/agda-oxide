# Retained calls through solved aliases

On Darwin arm64 with OxCaml 5.4.0+ox, build `4e41dbc8` (A) and its
solved-alias guard (B) with `dune build -j 3 agda-oxide/bin/agx.exe`.
Use a fresh process for each run.

## Oracle

Use `agda --no-libraries --double-check` and `ag2o check --jobs 1
--diagnostics compact --eval-mode MODE` for reference, cached, native
and projection. Start with the following source in `alias_bench.agda`.

```agda
{-# OPTIONS --safe --lossy-unification #-}
module alias_bench where
import Agda.Builtin.Bool as B

copy : B.Bool → B.Bool
copy b = b

data Triple : B.Bool → B.Bool → B.Bool → Set where
  pack : {x : B.Bool} → Triple x B.true x

use : {k : B.Bool} → Triple k k (copy B.true) → B.Bool
use _ = B.true

test : B.Bool
test = use pack
```

Agda 2.8.0 and both builds in all four modes accepted this case.
Changing `copy B.true` to `copy B.false` in the domain of `use` must
fail. The same mismatch remains with `copy B.true` in the middle
constructor index. A accepted both errors. B rejected both at the
use of `pack` on line 15, column 12, matching Agda.

For the reverse pair, change the constructor result to
`Triple x x (copy B.true)` and the domain of `use` to
`Triple k B.true k`. Both builds and Agda accept this and reject a
change to `copy B.false`. Finally, in the original example use
`Triple x x x` for the constructor and `Triple k k (copy B.false)`
for the domain. The target remains unsolved until the final index.
Both builds and Agda accept. The candidate also checked Cubical
`f92da774`'s original `Data/IterativeSets/OrderedPair.agda` in all
four modes (10 definitions).

## Equal outcomes

Replace the last two lines with 4,096 copies numbered `test0` through
`test4095` in both the original and the last example. Each checked
4,100 definitions. Use one copy named `test0` in the reverse rejection,
with the same mismatch at 15:13. Run `/usr/bin/time -lp` on the command
above in reference mode. The changed verdicts are excluded.

| Case | Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Solved | A | 0.04 | 0.04 | 28934144 | 503439244 |
| Solved | B | 0.05 | 0.04 | 29065216 | 494181832 |
| Solved | B | 0.04 | 0.04 | 28721152 | 493902398 |
| Solved | A | 0.05 | 0.04 | 28934144 | 503331621 |
| Unsolved | A | 0.04 | 0.04 | 29229056 | 502539600 |
| Unsolved | B | 0.05 | 0.04 | 29327360 | 502620243 |
| Unsolved | B | 0.05 | 0.04 | 28999680 | 502361982 |
| Unsolved | A | 0.05 | 0.04 | 29245440 | 502022186 |
| Reverse rejection | A | 0.00 | 0.00 | 11091968 | 47929403 |
| Reverse rejection | B | 0.00 | 0.00 | 11059200 | 48153013 |
| Reverse rejection | B | 0.00 | 0.00 | 11059200 | 48094738 |
| Reverse rejection | A | 0.00 | 0.00 | 11091968 | 47810433 |

Mean instructions fell 1.86% for solved aliases and rose 0.04% for
open targets and 0.53% for the reverse rejection. The highest RSS
increased by 131,072 bytes on the solved case. The short runs do
not support a timing claim.
