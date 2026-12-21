# 3489. Bound optional inspection of long call environments

TypeTopology's `UCinHAOmega` regressed between saved builds
`go184n` and `gs191n`. The earlier [wide call change](3258_inspect_wide_calls.md)
let a single successful inspection of a local family spend over
51 million steps traversing a captured environment.

For the optional unique inspection before a solution changes,
bound both retained spines by 32 eliminations, matching the
existing bound for opening a checked clause in `Unify_calls`.
Longer spines still require ordinary image comparison. The
regression checks admission at 32, fallback at 33 and rejection
when those images differ. Is the separate failure in the
Cartesian product of set quotients also due to repeated inspection? See the
[measurements](../bench/history/2026_12_22_long_call_environments/README.md).
