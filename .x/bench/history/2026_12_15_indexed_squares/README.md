# James construction and indexed squares

[Decision 1432](../../../decisions/1432_indexed_squares.md) · [Addition](additions.txt) · [Cumulative list](checked.txt)

The [previous 815](../2026_12_15_tc_projections/checked.txt) plus
James.Inductive.PushoutFormula bring [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
to **816 of 1,257** (64.92%). At 4ebfc5e8 matching stopped at 52:17.
With 50410b4a, integrated as d9b74008, all four modes checked the same
53 definitions. User seconds were 10.41, 10.60, 10.41 and 10.00 for
reference, cached, native and projection. Reduced remains unsupported
at 56:5 on a parameterized path constructor.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$u" "$u/Cubical/HITs/James/Inductive/PushoutFormula.agda"
```

In the clean export rooted at u, Agda 2.8.0 with --no-default-libraries
and the project's library flags accepted the same path. The reduced
checks include a missing reachable square and a different endpoint.

## Cost on Base

Substitute Base.agda for PushoutFormula.agda. The pinned compiler and
/usr/bin/time -lp in reference mode gave the same 13 definitions throughout.

| Build | Elapsed s | User s | Maximum RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 4ebfc5e8 | 9.24 | 8.41 | 650575872 | 83221960443 |
| Indexed squares | 8.49 | 8.34 | 648577024 | 83198685450 |
| Indexed squares | 9.18 | 8.78 | 647315456 | 83241816362 |
| 4ebfc5e8 | 9.21 | 8.93 | 648626176 | 83221956984 |

Mean instructions were within 0.01%. These runs show no clear speed change.
