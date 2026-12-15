# Splitting the positivity checker

[Decision 1587](../../../decisions/1587_positivity_modules.md) compares
the implementation at `d39a5802e` and the split modules on that same
base, using the pinned OxCaml native build. This is a structural change.

Run `Check.run` on a mutual function and datatype with one or 32 local
aliases. The function maps `true` and `X` to `X`, and `false` and `X`
to `Bool → X`. The constructor of `D true` uses the last alias applied
to `D false`. Bind the first alias to `F true`, and each subsequent alias
to the preceding one. The safe input uses the built-in Boolean module.
Include fresh checking and import resolution for each call, reusing the
input source. Run reference, cached, native and projection in that order.
After ten warm-up rounds, sum the per-call CPU times for 50 rounds, then
repeat with 150 rounds alternating which binary runs first. Each cell
contains five measurements in milliseconds. Bytes are per reference call.

| Aliases | Build | Steps | Bytes | 200 checks | 600 checks |
| --- | --- | ---: | ---: | --- | --- |
| 1 | Original | 96 | 169,928 | 20.458, 18.278, 17.891, 18.013, 15.439 | 57.996, 59.283, 52.355, 63.820, 56.421 |
| 1 | Split | 96 | 170,256 | 15.636, 20.634, 15.655, 16.614, 21.943 | 60.851, 61.644, 58.179, 56.519, 58.064 |
| 32 | Original | 437 | 367,048 | 46.942, 40.694, 39.140, 40.522, 39.619 | 137.041, 142.837, 118.588, 133.879, 127.278 |
| 32 | Split | 437 | 366,632 | 47.123, 49.252, 39.529, 40.713, 45.334 | 124.536, 134.755, 136.732, 129.718, 130.034 |

Both implementations checked five and 36 declarations respectively.
Reference allocation rose 328 bytes for one alias and fell 416 bytes
for 32. At 600 checks the median CPU changes were +0.32% and −2.87%.
The 200-check medians moved in the opposite directions (−7.77% and
+11.88%). The samples do not establish a consistent speed change.
In five separate 200-check process runs with `/usr/bin/time -lp`, median
retired instructions rose from 217,268,975 to 217,485,518 and from
498,644,543 to 501,440,788.
