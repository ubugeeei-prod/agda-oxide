# Checking five modules from source

The comparison uses the five roots listed before the December 13 README edit. This
replay used one Apple M5 Pro running macOS 26.4.1. Both programs ran
on the same machine with other development jobs active. Ag2O used
`e8da3c978`, the release profile, OxCaml 5.4.0+ox and Dune 3.22.2.
The upstream binary was the Nix Agda 2.8.0 build with the debug flag.

## Reproduction

Extract the src trees of the pinned standard library v2.4 at
`2a5a0dec` into std/src and agda-categories at `02be9337` into
cat/src. Use a directory outside any Agda library. Build Ag2O
with `dune build --profile release agda-oxide/bin/ag2o.exe`.
Run each checker once to warm up and three times to measure, each
time as a separate process under macOS `/usr/bin/time -lp`.

```sh
ag2o check --jobs 1 --diagnostics compact --include std/src std/src/Data/Nat/Properties.agda
agda --no-libraries --ignore-interfaces -i std/src std/src/Data/Nat/Properties.agda
```

Repeat with Data/Fin/Properties.agda, Data/Nat/DivMod.agda and
Data/List/Properties.agda under std/src. For cat/src/Categories/Morphism.agda
add `--include cat/src` or `-i cat/src` after std/src. The folder layout
includes no .agda-lib files. Ag2O performs its normal library discovery.
Agda reads each dependency from source and may write interfaces.

## Reading the samples

[Ag2O](ag2o.csv) and [Agda](agda.csv) retain all invocations, including
warmups numbered zero. All exited successfully. Standard output was
identical across repetitions of each checker on each root. Ag2O reported
2,099, 298, 121, 1,720 and 183 definitions in the order above.

For each measured row sum user and system seconds, then take the median
of the three sums. The timer has 0.01 s resolution. The host paused
during some runs. For example, the second measured Ag2O check of Nat
recorded 297.79 s elapsed and 0.31 s CPU. This is why the table reports
CPU time consistently across all rows. It cannot predict interactive
latency or the cost of a warm incremental Agda check. These selected
successful modules also say nothing about checker equivalence on other
inputs. See the [package results](../../../../README.md#package-coverage).

## Earlier builds on this machine

The [earlier paired runs](earlier.csv) compare release builds at
`5f61472d9` (5f) and `49f3c9bc5` (49) with the same Ag2O arguments.
Each starts with sample zero followed by six alternating pairs per
root. Only the four standard library roots had matching successful
output. Revision 5f rejected Categories.Morphism in Reasoning/Core.agda
at 100:26, so there is no timing comparison for it.

All four median elapsed times increased, including 0.52 to 0.61 s
for Nat and 0.665 to 0.915 s for List. Median retired instructions
increased on all four too. These runs preceded the
[directory lookup change](../2026_12_15_library_directory_reads/README.md),
which was measured in its own alternating pairs against 49. The runs
had different host loads, so use paired samples for changes over time.
