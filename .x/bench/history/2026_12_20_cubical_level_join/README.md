# Retry a universe join after comparing the carrier

The [trial change](../../../decisions/2821_cubical_level_join.md) lets a 20-line example derived from
Cubical.Homotopy.EilenbergMacLane.Properties infer two levels.
The full f92da774 module now reaches the path comparison at 966:14
from an unsolved implicit argument at 697:40. It remains uncounted.

The [ABBA ABBA control](controls.tsv) checked 163 definitions in
Cubical.HITs.Truncation.Properties on fresh one-job reference release
processes with compact diagnostics and default limits. From 21dece50b
to this change mean user time went from 3.8925 to 3.8575 s and peak
RSS from 319,717,376 to 320,339,968 bytes under concurrent load.
