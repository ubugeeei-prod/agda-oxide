# Independent parameters in record inversion

[Decision 2106](../../../decisions/2106_independent_record_fields.md)

Build the CLI with OxCaml 5.4.0+ox at `159f9049` and with the isolated
change `52323f47`. Run each check in a fresh process with default
budgets. For the four-mode checks add `--eval-mode` with each of
`reference`, `cached`, `native` and `projection`.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact \
  --include "$root" "$root/$file"
```

## Equal-output control

Set `root` to TypeTopology db9692d2's `source` directory and `file`
to `UF/Pullback.lagda`. All runs checked 71 definitions with identical
output. The four modes also agree on the candidate. The table gives
the default-mode process measurements in execution order.

| Revision | Wall s | User s | Maximum RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 159f9049 | 1.98 | 0.76 | 83886080 | 5182668370 |
| 52323f47 | 2.32 | 0.72 | 83951616 | 5159096236 |
| 52323f47 | 1.76 | 0.76 | 84180992 | 5154645845 |
| 159f9049 | 1.87 | 0.79 | 84000768 | 5146106376 |

Mean instructions fell 0.15% and mean peak RSS rose 0.15%.
Mean wall time rose 5.97% under concurrent load while user CPU time
fell 4.52%. Two runs per build do not establish a speed improvement.
The native renamer passed 28 cases and measured 80 bytes over
100,000 pattern inversions. The unifier passed 254 cases.

## Cubical regression

Use the Cubical f92da774 export as `root` and
`Cubical/HITs/SmashProduct/Base.agda` as `file`. The checker at
`91a511ce` accepted 197 definitions. At `159f9049` inference failed
at 305:7. With the change all four modes again report 197 definitions
with byte-identical output. The failing check is excluded from the cost
comparison.

Agda 2.8.0 accepts the original with the export's library flags.
Run `agda --no-default-libraries --ignore-interfaces "$file"` from
the export root. A separate run with the optional `--double-check`
fails in upstream `Foundations/Prelude.agda` at 588:39 with
`ShouldBePath`. The reduced example in the decision checks with that
option enabled.
