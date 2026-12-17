# Joined sections in Equality

Compare 23d11517e with [the suffix change](../../../decisions/2417_qualified_suffix.md)
on Darwin arm64. Each fresh release process ran the command below.
The three checks printed the same 751, 401 and 333 definition counts
and the same private import warning.

```sh
ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include .x/fixtures/git/equality/src --include .x/fixtures/git/standard_library/src \
  .x/fixtures/git/equality/src/{Equivalence,Equality,Bijection}.agda
```

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 5.54 | 4.45 | 339902464 | 46246397092 |
| After | 4.64 | 3.98 | 340869120 | 46211956680 |
| After | 4.06 | 3.99 | 338100224 | 46191214990 |
| Before | 4.06 | 4.00 | 339525632 | 46189681508 |

The largest peak RSS grew by 966,656 bytes. Retired instruction counts
differed by less than 0.13% across all four runs. Other workloads ran
concurrently. The samples do not establish a speed change.

With the same options on Function-universe.agda alone, Ag2O advanced
from a parse error at 2025:59 to an unsolved implicit argument at
2032:60. The package count remains unchanged. A separate Agda 2.8.0
run with double checking and explicit include paths encountered
unsolved constraints in the imported Equality module.
