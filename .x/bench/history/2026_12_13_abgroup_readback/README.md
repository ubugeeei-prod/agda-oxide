# Abelian groups within the upstream corpus deadline

The [readback change](../../../decisions/1025_constructor_solutions.md)
and [resumed field calls](../../../decisions/1024_resumed_fields.md)
bring three more upstream f92da774 roots under 30 seconds each.
[All 397 paths](checked.txt), including [the previous 394](../2026_12_13_assoc_list/README.md),
passed together with three workers. Agda 2.8.0 checked the same set
by the [importer procedure](../2026_12_13_reflected_set/README.md)
with Checked131 and SHA-256
`c1c5c4101bb449cdf4a80c5f4865b79a1d709bfa9bcbfdfd2464075fc9804bc5`.

## Independent checks

Run one fresh process at a time on Darwin arm64 using the development
build at eef9dbd8. Use `/usr/bin/time -lp`, `check --jobs 1 --diagnostics compact`,
the upstream directory as include path, and one original source.

| Algebra.AbGroup module | Definitions | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Base | 260 | 28.25 | 27.07 | 2,345,009,152 | 285,765,761,345 |
| Instances.DirectProduct | 2 | 28.02 | 27.40 | 2,529,296,384 | 289,344,652,260 |
| Instances.Hom | 50 | 28.57 | 27.29 | 2,513,682,432 | 288,000,338,145 |

These are targeted checks. The [ten-root exploration](targets.tsv)
before integrating resumed field calls ran five processes concurrently.
Each took 34–39 seconds. Seven reached a semantic diagnostic, five at
Data.Fin.Properties line 601 and two at Group.Abelianization.Properties
line 148. A full sweep at that concurrency could still time out.

## Equal-output control

Explicit reference evaluation of Base printed the same 260 definitions.
On 737ea029, wall times were 40.35 and 40.22 seconds, user times 39.76
and 39.30 seconds, peak RSS 3,395,846,144 and 3,395,633,152 bytes.
Sharing only constructor solutions took 34.47 and 34.94 seconds and
2,406,350,848 and 2,404,712,448 bytes. Inspecting calls as well took
28.13 seconds and 2,172,551,168 bytes before integrating resumed field
calls. The combined build took 27.74 seconds and 2,333,573,120 bytes.
The combined build used more memory than the intermediate build.
Other checks ran concurrently in some trials. A shorter structural
hash was discarded after the graph sharing test exceeded 5 GB RSS.
