# Transport in the reduced James construction

[Decision 1439](../../../decisions/1439_nested_transport.md) · [Additions](additions.txt) · [Cumulative list](checked.txt)

The [previous 816](../2026_12_15_indexed_squares/checked.txt)
plus the new checks bring [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
to **817 of 1,257** (65.00%).

Reduced stopped at 56:5 on path constructors at ee43b876. With
94d287ee, integrated as f29fd7a9, all four modes checked 50 definitions
with identical stdout and empty stderr. User seconds were 8.52, 8.50,
8.87 and 8.34 in reference, cached, native and projection order.
The integrated binary also checked PushoutFormula and Reduced in
one invocation. ColimitEquivalence still stops at 61:31.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$u" "$u/Cubical/HITs/James/Inductive/Reduced.agda"
```

Agda 2.8.0 accepted the same file under --no-default-libraries in
a clean export with the Cubical library flags. Its SHA-256 is
`73885d044ab846f9e4c2ae6bcb3d330f985a8eb154ea0c7f23b53314b1970f4f`.

## Cost

Substitute PushoutFormula.agda in the reference command under
/usr/bin/time -lp. With pinned OxCaml all four runs produced identical
output for 53 definitions. Mean user time rose 2.52% as the machine
load varied. Mean instructions fell 0.008%. No speedup is established.

| Build | Elapsed s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| ee43b876 | 8.54 | 8.39 | 644743168 | 81932290245 |
| 94d287ee | 9.17 | 8.93 | 645693440 | 81937819366 |
| 94d287ee | 11.29 | 10.62 | 643497984 | 81972595881 |
| ee43b876 | 11.48 | 10.68 | 643465216 | 81991534716 |
