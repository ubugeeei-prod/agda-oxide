# Discrete bouquets

[710 earlier paths](../2026_12_13_free_groups/README.md) and
`Cubical/HITs/Bouquet/Discrete.agda` give at least 711 of 1,257
files (56.56%) on f92da774. Agda 2.8.0 and all four Ag2O evaluation
modes checked this module. The reference build with the
[path argument fix](../../../decisions/1118_path_argument_order.md)
on 4173d004 checked 93 definitions in 1.46 user seconds. The earlier
checker stopped at the implicit argument to congP on line 65.

## Equal output

For a control rename the module to `bouquet_explicit`, add the library
options and supply `{y = co←base ∘ fst}` to congP on line 65. Use
`/usr/bin/time -lp ag2o check --jobs 1 --include ROOT --diagnostics compact
bouquet_explicit.agda` in reference mode on Apple Silicon. Compare the
free group fixes on 5a739f23 with those fixes plus the path argument
change. Both check 93 definitions. After warmup,
[eight alternating pairs](pairs.csv) give these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Free group fixes | 1.48 | 1.36 | 182,575,104 | 9,931,805,172.5 |
| Path argument order | 1.495 | 1.38 | 182,484,992 | 9,932,419,306 |

This small increase is on the explicit control. The original source
now checks without the extra argument.

## Replay before the additional file

On 4173d004 the ag2o and agx executables were byte identical.
In reference mode 47 invocations with one worker rechecked all
710 previous paths using the earlier import lists and individual
files. Count each distinct path once. The v2.4 standard library
replay with two workers and batches of 1,024 and 163 reproduced the
output and diagnostics of 5a739f23 byte for byte. All four modes
also agreed on the output for the 139 local specification files
after adding the interval permutation proof.
