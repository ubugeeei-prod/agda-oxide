# Separate reflected values, syntax and TC execution

Metaprograms exposed 2,402 lines of interpreter operations and state.
Keep the tactic, macro and declaration entry points together. Give
reflection values, terms, clauses, generated declarations, queries and
TC execution private modules. Pass the recursive term checker to the
clause builder so generated bodies still elaborate under their actual
scope. The new modules preserve the existing step charges. The longest
implementation is 558 lines.

Declare the existing public operations and types explicitly. A printed
signature lost the layout of three polymorphic functions and the stateless
mode of two others. With those annotations in place, the pinned compiler
accepts both directions of module inclusion against the original source.

Move the interpreter laws, tactic elaboration, pair patterns, copatterns,
generation, checkpoint and reduction proofs into the six matching files.
Keep the original imports available through explicit public exports from
`metaprograms.agda`. Check all seven files with Agda 2.8.0.2 in safe
mode, without K and with double checking. The largest proof is 212 lines.
The Agda models and macro examples have separate scope from the native
tests. Agda reserves `unquote` in module names. Rename both affected test
modules to match the new stems. The single metaprogram executable still
runs all 62 cases and its trace is byte identical. The 91 pragma cases
also match.

Compare the serialized results of 231 calls to `Check.run`. These cover
99 repository fixtures, nine representative sources each at the default
limit and seven explicit step limits, 54 builtin targets and six tactic
inputs. All 68 successes, 121 rejections and 42 resource failures matched
byte for byte. Compare declaration counts, debug messages, remaining
steps, evaluation and projection hits, warnings and diagnostics including
source bytes, spans and text.

## Checking cost against `d725b1f08`

The first split captured aliases in closures, adding 8 to 184 bytes per
reflection check. Use direct module references. In a generated clause,
capture its run once and derive the session from that run. Fill the
telescope array in the same ascending index order, leaving each slot
empty unless lookup succeeds inside the original scope. The direct
loop avoids a second callback. Eight inputs then matched allocation
exactly, and a generated identity clause saved eight bytes. The control
inputs also show timing variation on paths that never run a macro.

Use OxCaml 5.4.0-ox9 on an Apple M5 Pro. Link separate native executables
with `-O3 -opaque`. Warm each input once and collect the major heap.
Measure ten fresh checks per sample, including source construction
and structural result comparison. Alternate the process order for
seven pairs. Report allocated bytes per check and median CPU
milliseconds per check. The small increases are included.

The first three inputs check a generated identity clause, an identity
pattern lambda and rollback after a failed unification branch. The
remaining inputs use the shared source prelude with numeric addition, a
reflected unification, a postulate under `--safe`, an invalid EQUALITY
target, unsupported `solveInstanceConstraints` and three builtin imports
(Float, Word and Char), respectively.

| Input | Bytes before | Bytes after | ms before | ms after | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| clause | 5822920 | 5822912 | 5.776 | 5.411 | -6.32% |
| lambda | 5836824 | 5836824 | 5.054 | 5.093 | 0.77% |
| recovered | 5809440 | 5809440 | 5.009 | 4.92 | -1.78% |
| numeric | 1056872 | 1056872 | 0.559 | 0.609 | 8.94% |
| reflected | 5669560 | 5669560 | 5.038 | 4.983 | -1.09% |
| safety | 1030040 | 1030040 | 0.55 | 0.608 | 10.55% |
| badrole | 1027496 | 1027496 | 0.563 | 0.599 | 6.39% |
| tactic | 5652912 | 5652912 | 4.755 | 4.66 | -2.00% |
| imports | 2210752 | 2210752 | 1.597 | 1.358 | -14.97% |

Paired samples in milliseconds per check, before/after.

| Input | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| clause | 6.039/5.411 | 5.776/5.708 | 6.107/5.524 | 5.803/5.097 | 5.348/5.542 | 5.128/5.008 | 5.112/5.027 |
| lambda | 5.353/5.133 | 5.016/5.195 | 5.395/5.033 | 4.761/4.811 | 5.098/5.366 | 5.054/4.983 | 4.748/5.093 |
| recovered | 5.009/4.860 | 4.954/4.877 | 5.188/5.173 | 4.790/4.920 | 5.236/4.604 | 4.745/5.197 | 5.373/5.290 |
| numeric | 0.600/0.769 | 0.554/0.609 | 0.642/0.751 | 0.558/0.597 | 0.559/0.562 | 0.550/0.628 | 0.598/0.551 |
| reflected | 5.038/5.149 | 5.620/4.983 | 6.087/5.129 | 5.228/4.750 | 4.494/4.780 | 4.779/5.650 | 4.897/4.828 |
| safety | 0.550/0.579 | 0.564/0.666 | 0.718/0.608 | 0.540/0.539 | 0.545/0.730 | 0.544/0.578 | 0.577/0.611 |
| badrole | 0.515/0.561 | 0.528/0.646 | 0.648/0.599 | 0.579/0.692 | 0.627/0.618 | 0.510/0.522 | 0.563/0.594 |
| tactic | 4.770/4.809 | 4.365/4.519 | 4.715/5.189 | 4.520/5.017 | 5.175/4.346 | 4.834/4.660 | 4.755/4.517 |
| imports | 1.745/1.338 | 1.691/1.487 | 1.597/1.884 | 1.509/1.548 | 1.337/1.358 | 1.652/1.325 | 1.513/1.356 |
