# Cubical paths to applied fields

Recheck the 13 roots that first stopped at HITs.Nullification.Base
line 16 or HITs.Localization.Base line 17 on upstream Cubical
`f92da774`. The [individual exit codes](targets.tsv) show two
successes, eight rejections at HITs.Localization.Properties line 16
and three checks that ran out of steps. Each base module checks 14
definitions with identical output in reference, cached, projection
and native modes.

The [380 paths](checked.txt) contain all
[previous 378](../2026_12_13_path_with/README.md) and both additions.
Run them together with three workers. Agda 2.8.0 accepted the same
list using the [importer procedure](../2026_12_13_reflected_set/README.md)
with name Checked103 and SHA-256
`073965df6f8e1be7de2ddd8ef5c63d033f2de1218f9172c8f93d058ede448628`.

## Equal-output control

Check Structures.MultiSet and HITs.James.Base in a single fresh process
with one worker and reference evaluation on Darwin arm64. Both pinned
OxCaml development builds reported eight and 18 definitions with
identical stdout. Alternate order, drop a warmup pair and use
`/usr/bin/time -lp`. Other package checks ran concurrently.
[Eight timed pairs](pairs.csv) gave these medians.

| Build | Wall ms | User ms | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| 774297a4 | 960 | 915 | 123,535,360 |
| [Candidate](../../../decisions/1016_applied_fields.md) | 960 | 920 | 123,854,848 |

Wall time was unchanged. User time rose 0.5% and peak RSS rose 0.3%.
