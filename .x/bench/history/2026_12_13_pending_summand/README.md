# Inference under a pending recursive call

Compare 5cbcb1ba with [the shared blocker predicate](../../../decisions/0882_pending_summand.md)
on Darwin arm64 with OxCaml 5.4.0+ox, Dune development profile.
From the Cubical f92da774 checkout copy Cubical/Data/FinData/Properties.agda
to FinFirst.agda, rename its module to FinFirst and replace `+-suc _ _`
on line 37 with `+-suc (toℕ<n i .fst) _`. This control gives both builds
the same 96 definitions. Only unmodified files count towards coverage.

Run `/usr/bin/time -lp agx check --include . FinFirst.agda` in fresh
processes with alternating order. Discard one warm-up pair and check
stdout equality in all [nine pairs](samples.csv). Median wall and user
time moved from 0.60 s and 0.54 s to 0.58 s and 0.53 s. Median peak RSS
changed from 77,234,176 to 76,677,120 bytes and retired instructions
from 4,040,596,968 to 4,039,223,118. Other jobs ran concurrently.
