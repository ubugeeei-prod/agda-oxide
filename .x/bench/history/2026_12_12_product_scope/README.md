# Scope restriction under arithmetic

Compare e8189882 and [the restriction change](../../../decisions/0876_product_scope.md)
with OxCaml 5.4.0+ox in the Darwin arm64 development profile. In the
Cubical f92da774 checkout copy Cubical/Data/Nat/Order.agda to FourIndices.agda,
rename the module to FourIndices and supply k explicitly on recursive
calls at 162, 261, 355 and 360. Bind it by name in the first two clauses.
This control checks all 189 definitions on both builds. Only the original
source counts for coverage.

Use fresh processes under `/usr/bin/time -lp agx check --include . FourIndices.agda`,
alternating order, discarding a warm-up pair and comparing stdout for each
of [nine measured pairs](samples.csv). Other work ran concurrently.
Median wall and user times remained 0.33 s and 0.32 s. Median peak RSS
rose from 64,651,264 to 64,667,648 bytes. Median retired instructions
rose from 2,881,428,791 to 2,881,559,143.
