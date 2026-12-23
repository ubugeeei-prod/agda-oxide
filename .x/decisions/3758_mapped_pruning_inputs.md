# Keep the arguments of paired maps during pruning

While inferring the two endpoints of commutativity in agda-unimath,
the metavariable is applied to two images of the same quotient map.
The other side is a blocked operation applied to two images of the
abelianization map. Reading its free variables expanded the entire
construction of the map on the quotient and exhausted the budget
before deciding which arguments could be dropped.

Use the [conservative support rule](3728_rigid_support.md) when
both sides end in two applications of one map each. The maps may
differ across the equation. Require completed map and operation
heads and ordinary lossy inference with retained calls. Use the
usual readback outside those conditions, including during operand
capture, rewriting and interval reads. Keeping a call can retain
extra variables. No additional variable can be dropped this way.

The four-mode test uses constant maps to make the difference
observable. It checks the retained variables, both mismatched pairs,
an incomplete map and unique inference. The focused release suite
passed 443 unification cases.

Compare 09bdcd8ba with the candidate built at 110ecaced (only a
decision record changed between those revisions) plus the two
unification files in this change. Use `OCAMLRUNPARAM=o=25` with
the default checker limits.

```sh
src=.x/fixtures/git/agda_unimath/src
rtk proxy ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$src" "$src/group-theory/abelianization-groups.lagda.md"
```

The original stopped at 176:13 after 47.54 seconds of user CPU
with 1,461,420,032 bytes peak RSS. The candidate reached 304:3
after 43.72 seconds with 1,274,658,816 bytes peak RSS. These are
different outcomes. Neither counts as coverage. Can the termination
checker expand the remaining function parameters without first
normalizing their dependent types?

See the [control measurements](../bench/history/2026_12_23_mapped_pruning_inputs/README.md).
