# Scope under a neutral map

Compare `6812d41e` with [decision 0829](../../../decisions/0829_neutral_map_scope.md)
on Darwin arm64 with pinned OxCaml 5.4.0+ox in the Dune development
profile. In module `map_bench` import builtin naturals renaming Nat to ℕ,
booleans, equality and lists. Use the neutral map case in `metas_test.ml`
and repeat its final signature and clause as ok0 through ok63, supplying
`mapped {suc} xs` so both revisions finish. Agda accepted the control.

Run `agx check --jobs 1` in fresh processes with 16 copies of the path.
Both builds reported 69 definitions per copy. Alternate order, discard
one warm-up pair and collect nine pairs with `/usr/bin/time -lp`.
Wall and user medians stayed at 0.05 s and 0.04 s. Median peak RSS
rose from 21,102,592 to 21,250,048 bytes. Median retired instructions
grew from 536,071,023 to 536,122,400 (+0.01%). Other work ran
concurrently. [Raw pairs](samples.csv)
