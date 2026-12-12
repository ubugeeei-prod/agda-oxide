# Dotted let values

Compare the development build at a5aeed67 with the
[dotted let change](../../../decisions/0957_dotted_let_values.md)
on Darwin arm64, OxCaml 5.4.0+ox. Copy the first 115 lines of
standard-library v2.4 System/Random.agda into RandomPrefix.agda and
change the module name to RandomPrefix. Both builds check 23 definitions
with identical output before the first affected binding. Run
`/usr/bin/time -lp agx check --include <src> RandomPrefix.agda` in
fresh processes. Discard one warm-up pair and alternate the order in
[seven pairs](checks.csv). Other verification ran concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.49 | 0.49 |
| User seconds | 0.46 | 0.45 |
| Peak RSS bytes | 111,591,424 | 111,558,656 |
| Retired instructions | 4,138,813,606 | 4,138,692,727 |

The shared prefix shows no clear timing change. The full check now
succeeds, so comparing its time to the earlier rejection would measure
different work.
