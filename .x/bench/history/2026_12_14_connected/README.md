# Transport in Homotopy.Connected

## Package replay

The [previous 753 modules](../2026_12_14_empty_eta_field/README.md)
passed again in this build. The five additional modules below bring
the total to **758 of 1,257 (60.30%)**. Each module must check with
its imports. We use the default budget for each entry point and
count each file once, including modules imported in multiple checks.

| New module | Definitions |
| --- | ---: |
| `Cubical.Homotopy.Connected` | 164 |
| `Cubical.Homotopy.Serre.Connectedness` | 17 |
| `Cubical.Homotopy.WedgeConnectivity` | 10 |
| `Cubical.HITs.Pushout.PushoutProduct` | 19 |
| `Cubical.HITs.James.LoopSuspEquiv` | 38 |

Use the command below with each module's relative path.
Agda 2.8.0 also checked the five originals with the package flags.

Four further checks remain outside this count. `EilenbergMacLane.Base`
has an unsolved implicit argument at 54:17. `SequentialColimit.Properties`
fails conversion at 117:88. `Sn.Properties` has an ambiguous constructor
at 451:63. `BlakersMassey` exhausts the checking budget.

## Connected in four modes

At Cubical f92da774, test609 stopped at line 205 of
`Cubical/Homotopy/Connected.agda`. Retrying transport levels took
test617 to line 358. Delaying the applied base of a motive took
test623 to line 633. With the [scoped level change](../../../decisions/1148_connected_transport.md),
test630 checks the original using the default limits. Run each mode
separately with the unmodified checkout as ROOT.

```sh
ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/Connected.agda
```

| Mode | Checked definitions | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| reference | 164 | 35.41 | 22.76 | 1,756,086,272 |
| cached | 164 | 33.37 | 22.41 | 1,756,872,704 |
| projection | 164 | 32.25 | 22.93 | 1,737,867,264 |
| native | 164 | 25.34 | 22.80 | 1,755,299,840 |

Each row is one serial run under concurrent machine load. These
timings establish completion within the checking budget. They
cannot rank the evaluation modes.

Agda 2.8.0 checked the original with the upstream library flags, cached
dependencies and a fresh target. The separate `--double-check` run
on reduced examples accepted ten and rejected eight. All four evaluation modes agreed with these 18
outcomes. Compared with test609, test630 accepts seven more of
the positive examples and continues rejecting all eight negatives.
The checked-in examples cover the three failure sites and the
danger of accepting incomplete transports or a reversed path.
A dependent Pi input may still prevent retaining the codomain level.
The new guard only handles identity substitutions over the outer
context.

## Equal-output control

Both development builds check `Cubical/Functions/Fibration.agda`
with identical output (30 definitions). Use the command above with
that file and `/usr/bin/time -l`. After one warmup pair, take
[eight pairs](pairs.csv) in fresh processes on Apple Silicon.
Alternate order, starting with test630. The medians include the
intervening suspension work and concurrent machine load.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test609 | 0.310 | 0.285 | 52,699,136 | 2,027,116,621 |
| test630 | 0.315 | 0.280 | 53,108,736 | 2,031,376,786 |

Median peak RSS rose by 400 KiB and retired instructions by 0.21%.
Wall and user time moved by five milliseconds in opposite directions.
