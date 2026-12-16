# Unit group under the default checker budget

The [previous 825](../2026_12_16_group_path/checked.txt) and
[one addition](additions.txt) give a cumulative [826 of 1,257
upstream Cubical modules](checked.txt) (65.71%). This is a lower bound.
The new root is Cubical/Algebra/Group/Instances/Unit.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f, SHA-256
db0d67e4c78be969923da43271c0af394f403b577085c4eb3bfe7751448c976b.

Agda 2.8.0 accepted the original using `agda --no-default-libraries`
from a private copy. The previous local reference checker exhausted
the 100 million step budget. The new checker accepted 57 definitions
in each mode. The [fresh checks](integration.tsv) include GroupPath
and IsomorphismTheorems as separate roots under the same default limit.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --eval-mode "$MODE" "$FILE"
```

## Choosing a bounded table

Use the [GroupPath ABBA protocol](../2026_12_16_group_path/README.md)
on a shared M5 Pro with OxCaml 5.4.0+ox in release mode. Use the
default step limit throughout, including for the full GroupPath input.
The baseline groupok is cb1f98fd5ddbc517731c072e9f6c908ab52c674b.
For [2270](../../../decisions/2270_global_call_buckets.md), compare
[three entries per global bucket](thirdbench.tsv) with a separate
[four-entry experiment](unitbench.tsv). Each series has its own baseline.
All forty processes exited successfully with identical reports per input.
Percentages compare the arithmetic means of the two runs of each build.

| Input | Instructions | Peak RSS | User CPU | Wall | Four-entry instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| GroupPath | −3.63% | −8.94% | −4.51% | −0.80% | −3.05% |
| gp158 | +2.57% | +2.87% | −0.37% | −5.40% | +2.56% |
| OrderedPair | +0.14% | +0.23% | −1.49% | −1.32% | +0.97% |
| Sigma | +0.18% | 0.00% | −0.95% | +1.83% | +2.08% |
| Sum | +0.25% | +0.14% | +2.64% | −6.18% | +2.48% |

Keep 256 slots. The 384-slot variant increased peak RSS for Sum by
7.24% and Sigma by 5.88%. Both alternatives used more instructions
on the short GroupPath prefix. Wall times vary with concurrent builds.
Algebra/Group/Exact still exhausted the default budget.
