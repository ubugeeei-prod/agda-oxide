# Wedge properties

The [wedge changes](../../../decisions/1056_wedge.md) add
HITs.Wedge.Properties (270 definitions) and HITs.Wedge (the public
entry point) to the [previous 512](../2026_12_13_two_sphere/checked.txt)
on Cubical f92da774. Reference, native, cached and projection gave
identical output for both files with
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
Agda 2.8.0 accepted the [514 paths](checked.txt) following the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked316 and SHA-256
`fa4ab392a912c8b0e4d8ec445bc4fc9a03368e3897c4aab0d945d964d881c92e`.

All four modes agreed with Agda on four positive and six negative
examples, including a changed function parameter, extent, side, base,
pointwise image and path boundary. All modes reproduced the 171 pinned
[Cubical successes](../2026_12_13_path_demand/README.md#pinned-cubical-v09)
and the 103 agda2hs successes. Codata.Everything passed independently.
A preliminary build reached the step limit on Homotopy.Hopf,
HITs.RPn.Base, HITs.Sn.Properties, HITs.SmashProduct.Base and
HITs.Susp.SuspProduct. None contributes to this result.

## Whole-list replay at ad2a92f6

After [deferring transport](../2026_12_13_path_demand/README.md),
the reference evaluator checked the previous 512 files together
with `--jobs 8` in 566.48 s with peak RSS 17,424,334,848 bytes.
Removing the prefix through the root directory from each success
line gave SHA-256
`7fce57b0aabf71a26c8d6ac7a85b20829195d5a36c6eef78a7a77dff13b13c1a`.
The ordered file names matched the list exactly.

## Equal-output control

Repeat the [alternating control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against ad2a92f6. HITs.FiniteMultiset.Properties and HITs.S2.Base
gave identical output in [eight pairs](pairs.csv). Median wall time
went from 885 to 880 ms. User time stayed at 850 ms. Median peak
RSS fell from 130,842,624 to 96,067,584 bytes and retired instructions
from 7.544 to 7.512 billion. Other checks ran concurrently.

## Whole-list replay after the lambda fix

The first 514-file replay exposed stale Pi metadata in Data.Nat.Triangular.
After the [fix](../../../decisions/1058_reclosed_lambda.md), all 514 paths
in checked.txt passed in one process with eight jobs and compact diagnostics.
The development build included the literate reader and had executable SHA-256
`999cc6b2ddd1b09438e72d76b8a3601605e1584347c38a453b63f76a99cbc0a4`.
The 514 output lines had SHA-256
`23d8a1359139cfd0ad178e51d3175e51e7f1af82bc284e8c4a9b300ab7c91269`
with the checkout at `/private/tmp/agx_delivery_4ea3/.tools/official97`.
This correctness run shared the host with other work.
