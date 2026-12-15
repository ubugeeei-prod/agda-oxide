# Separate module argument resolution and copy checks

Keep section instantiation and registration in Applied_modules. Extract
name lookup, abstract constructor checks and alias copying in Applied_copies.
Resolve module arguments and projection parameters in Applied_arguments.
Re-export the same operations, and use direct references from closures.
The compiler accepted both directions of module inclusion. The longest
implementation is 647 lines. The [measurements](../bench/history/2026_12_15_applied_modules/README.md)
explain the placement of the section helpers.

Keep both suites in the original executable. Register argument and
copy cases in their original order. Keep the generator in the test
entry point so the replay command can still find it. The largest
test file has 607 lines. Compare all 39 registration expressions with
the compiler parser, including both arms of the environment switch.
The 37 named cases and the pinned 3,000-case differential test produced
identical traces. With seed 1, the dump branch generated 96 byte-identical
files and matching verdicts. Agda 2.8.0.2 checked the separate models of
scope lookup and ambiguous readings in safe mode without K and with
double checking.

Compare 144 serialized results of `Check.run` including source bytes,
spans, diagnostics, warnings, declarations, debug messages, remaining
steps and evaluation and projection hits. Use 96 generated module
applications and six sources at default fuel and limits 0, 1, 10, 100,
1,000, 10,000 and 100,000. The 55 successes, 63 rejections and 26
resource failures match byte for byte.
