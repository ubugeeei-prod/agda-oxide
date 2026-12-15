# Separate builtin checks from pragma dispatch

The 2,534-line Pragmas module mixed file options and warnings with
the signatures, shape checks and installation of builtins. Keep file
and declaration dispatch in Pragmas. Give arithmetic and primitive
signatures, intrinsic installation, datatype checks, reflected roles
and binding dispatch five private modules in the same library. The
largest implementation now has 508 lines.

Include the operations at the original entry point. Declare the two
reflection types there so their public constructors retain their
original paths. Compile the old and new modules against each other's
module types with strict sequence and format checks. Both passed.
Agda reserves `primitive` even inside an underscore-separated name, so
rename the matching test module to `intrinsic_bindings_test` and keep
its cases and order intact.

Agda 2.8.0.2 checked the five adjacent specifications with `--safe`,
`--without-K` and `--double-check`. They model the subtraction equations,
the completion of primComp, equality arity, reflection fields and
duplicate precedence. These proofs concern the models. Native checks
exercise the compiler. Both test executables produced identical progress
and result lines for 91 pragma and 62 metaprogram cases.

Compare the serialized results of 207 calls to `Check.run`. These cover
99 repository fixtures, six representative sources each at the default
limit and seven explicit step limits, 54 builtin targets and six tactic
inputs. All 59 successes, 121 rejections and 27 resource failures matched
byte for byte. Compare declaration counts, debug messages, remaining
steps, evaluation and projection hits, warnings and diagnostics including
source bytes, spans and text.

## Checking cost against `985253438`

Use OxCaml 5.4.0-ox9 on an Apple M5 Pro. Link separate native executables
with `-O3 -opaque`. Warm each input once and collect the major heap.
Measure ten fresh checks per sample, including source construction
and structural result comparison. Alternate the process order for
seven pairs. Report allocated bytes per check and median CPU
milliseconds per check. The small increases are included.

The inputs use the shared source prelude with numeric addition, a
reflected unification, a postulate under `--safe`, an invalid EQUALITY
target, unsupported `solveInstanceConstraints` and three builtin imports
(Float, Word and Char), respectively.

| Input | Bytes before | Bytes after | ms before | ms after | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| numeric | 1091304 | 1091304 | 0.488 | 0.471 | -3.48% |
| reflected | 5880640 | 5880640 | 3.244 | 3.197 | -1.45% |
| safety | 1064200 | 1064200 | 0.386 | 0.379 | -1.81% |
| badrole | 1061656 | 1061656 | 0.367 | 0.365 | -0.54% |
| tactic | 5862904 | 5862904 | 3.061 | 3.127 | 2.16% |
| imports | 2256896 | 2256896 | 0.957 | 0.94 | -1.78% |

Paired samples in milliseconds per check, before/after.

| Input | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| numeric | 0.509/0.449 | 0.520/0.494 | 0.462/0.471 | 0.470/0.459 | 0.458/0.510 | 0.488/0.510 | 0.535/0.469 |
| reflected | 3.441/3.380 | 3.121/3.021 | 3.244/3.178 | 3.131/3.212 | 3.157/3.197 | 3.340/3.246 | 3.286/3.056 |
| safety | 0.402/0.376 | 0.381/0.374 | 0.380/0.383 | 0.386/0.376 | 0.415/0.408 | 0.414/0.379 | 0.376/0.379 |
| badrole | 0.400/0.360 | 0.359/0.364 | 0.421/0.385 | 0.367/0.365 | 0.368/0.376 | 0.365/0.362 | 0.366/0.373 |
| tactic | 3.221/3.075 | 3.074/3.130 | 2.981/3.041 | 2.938/3.030 | 3.004/3.127 | 3.061/3.169 | 3.087/3.296 |
| imports | 1.011/0.942 | 0.901/0.903 | 1.006/0.891 | 0.946/0.974 | 0.957/0.940 | 1.007/1.078 | 0.933/0.903 |
