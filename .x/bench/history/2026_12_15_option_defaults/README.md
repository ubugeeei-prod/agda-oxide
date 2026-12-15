# Default option lookup under imports

[Decision 1450](../../../decisions/1450_option_defaults.md)

Baseline a475f515, candidate ded25f0f (integrated as e3badbf5).
Pinned OxCaml on Apple Silicon. Each row lists baseline, candidate,
candidate, baseline. Commands overlapped other jobs. The output matched
for all pairs, including all four evaluation modes for names.

```sh
f=.x/fixtures/git/agda_unimath/src
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$f" "$f/$MODULE.lagda.md"
```

| Module | Definitions | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | --- | --- | --- |
| lists/lists | 39 | 0.31 0.29 0.28 0.31 | 56033280 55328768 55427072 55083008 | 2314283276 2267668572 2263979680 2316953777 |
| reflection/names | 6 | 0.31 0.30 0.29 0.31 | 56541184 56131584 55918592 55984128 | 2329838474 2275364952 2269586901 2323539732 |
| foundation/equivalence-classes | 81 | 6.14 6.31 6.11 6.10 | 685457408 683245568 681967616 683638784 | 46601109621 46429077564 46436684079 46630992477 |

Mean instructions fell 2.15%, 2.33% and 0.39% respectively. Mean
user time increased 1.47% on equivalence classes. A fourth control,
foundation-core with 74 public imports, used 0.60% fewer instructions
and 0.39% more user time. These timings do not support a general speedup.

An alternative using Names.update saved 0.13% instructions on equivalence
classes but cost 1.14% user time and 0.42% peak memory. An eight-byte
comparison on foundation-core saved 0.09% instructions and cost 0.84%
user time. Neither experiment was retained.
