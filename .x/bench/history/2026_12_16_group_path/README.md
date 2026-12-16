# GroupPath under the default checker budget

The [previous 823](../2026_12_16_composed_record_fields/checked.txt)
and [two additions](additions.txt) give a cumulative [825 of 1,257
upstream Cubical modules](checked.txt) (65.63%). Each addition passes
as a fresh root including its imports, with the original library flags
at f92da774dd687f717fd0db4e095768e1b73c7a8f. Downstream dependents
still need their own checks.

## Default limits

Use the pinned OxCaml 5.4.0+ox release profile on the shared M5 Pro.
Compare boundkey (22cab74b902c7b8badff0a9b3c23a193a5ed69ed) and
groupok (the same commit with [2269](../../../decisions/2269_solution_scope.md)).
The earlier reference evaluator exhausted the default budget on
both inputs. With solution sharing, all [eight fresh runs](integration.tsv)
passed at the default 100 million steps.

Run from the Cubical checkout, with FILE relative to its root.
The GroupPath reference run used the CLI default.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --eval-mode "$MODE" "$FILE"
```

Agda 2.8.0 accepted both originals with `agda --no-default-libraries`
from a private copy. The files are under `Cubical/Algebra/Group/`.

| File | Definitions in each mode | SHA-256 |
| --- | ---: | --- |
| GroupPath.agda | 127 | f2699b7efd47743ed19115f2bcf6569fe1ef0ccfb83ca2ada47339b683670631 |
| IsomorphismTheorems.agda | 75 | aec00b88fa6bc4d8d79f8faa39ed6318e436461d2b4243820dfcc75cadec7ad7 |

## Equal-output comparison

Follow [the same ABBA protocol](../2026_12_16_call_bounds/README.md)
with 150 million steps for GroupPath only. Each of the [20 runs](runs.tsv)
exited zero. All stdout streams match byte for byte for each input.
Percentages compare arithmetic means of two fresh processes per build.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| GroupPath | −16.73% | −2.92% | −17.03% | −23.62% |
| gp158 | −6.66% | −4.76% | −7.33% | −14.84% |
| OrderedPair | +0.06% | −0.25% | +3.54% | +8.06% |
| Sigma | −0.39% | −0.36% | −2.69% | −15.22% |
| Sum | −0.48% | −0.89% | 0.00% | −3.42% |

Both GroupPath pairs dropped from about 168 to 140 billion instructions.
The baseline wall times were 26.74 and 36.64 seconds under concurrent
load. OrderedPair used more CPU and wall time. Treat timing differences
on the smaller controls as inconclusive.
