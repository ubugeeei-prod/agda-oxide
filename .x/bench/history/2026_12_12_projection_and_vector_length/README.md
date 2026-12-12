# Field projections during checking and vector length at run time

The two trials use the checked Agda core at `3bbb543e`, the pinned OxCaml
5.4.0-ox9 and Dune release builds on Apple M4 Max, macOS 26.0 arm64.
Both change the amount of work required by a reduction. Neither emits
machine code. Standard-library inputs come from submodule `2a5a0de`.
[Decision](../../../decisions/0820_field_projection_and_vector_length.md)

## Evaluating a field during type checking

The profiler counts definitions and case-tree shapes after builtin dispatch.
It follows up to 32 argument-consuming binders. On `Data.Bool.Solver` it
observed 7,376,357 saturated calls whose body projects from a bound variable.
They consumed 33,755,111 binders. The same shape accounted for 59,884 calls
and 273,550 binders in `Data.Nat.Properties`. Across three serial roots
the counts were 64,536 and 297,826. The largest single contributor by calls
in both individual roots was `Relation.Binary.Bundles.Setoid._≈_`.
[All shape counts](shapes.csv) · [Ten most frequent projection definitions per workload](fields.csv)

The fixed evaluator recognizes the binder chain on each call. The planned
evaluator consults a 256-slot per-session table holding the tree identity
and its argument slot, field and projection, or a miss. A fork starts with
an empty table. Both paths pass the original value to the kernel projection
and charge one body step. Partial and over-applied functions, longer chains
and other trees use ordinary evaluation. Recognition also costs time on
functions that miss. A cache collision requires recognition again.

| Fresh check, nine rounds | Reference ms | Fixed ms | Planned ms | Fixed faster in pairs | Planned faster in pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data.Nat.Properties | 232.72 | 229.06 | 231.25 | 9/9 | 6/9 |
| Data.Bool.Solver | 5,004.47 | 4,962.19 | 5,066.99 | 4/9 | 3/9 |
| Three roots | 337.72 | 339.20 | 340.87 | 3/9 | 4/9 |

The table reports separate medians. On the solver the median *paired*
time change was +0.31% fixed and +1.34% planned. The fixed path removed
810,122,664 allocated bytes, exactly 24 bytes per elided binder. The plan
removed 740,023,928 bytes. Peak process RSS in one separate sample was
701, 705 and 708 MB respectively. The solver used 24,661,954 evaluation
steps in all modes. The three-root run checks Nat.Properties, Function.Bundles
and Algebra.Bundles with one worker. The driver rotates mode order and
checks status, stdout and stderr. Samples include startup and imports.
[Fresh processes](check.csv) · [Allocation, steps and peak RSS](work.csv)

A second driver opens a document importing Nat.Properties and changes its
last declaration through the LSP synchronization handlers. Seven rotated
rounds produced identical diagnostic messages across modes, including the
invalid edit and its repair. Median valid-edit latencies were 239.2, 239.7
and 245.0 ms. The byte-identical edit reused the retained report in
3.6–4.3 µs across the three medians. These measurements include checking,
linting and constructing the diagnostic notification in process. Framing and
editor transport are outside the timer. [Edit samples](edits.csv)

The kernel tests compare concrete fields, rigid and defined neutral values,
an open meta, a blocked value, a solved meta, partial and extra arguments,
and a fork after replacing a tree. The depth and fuel boundaries use the
same failures as the reference. The Nat.Properties CLI returned success at
529,459 steps and resource status 3 at 529,458 in all modes.

## Returning the length of a mapped vector

The input type is `{n : Nat} → Vec Nat n → Nat`. The trial recognizes the
checked bodies of the entry, structural map, structural length and an element
function of the form `x ∸ k` for a representable Nat literal. It follows
global IDs from the entry and checks the actual constructor layout, field
positions, recursive arguments and builtin subtraction. A checked revision
owns the plan. An immutable array is admitted after all elements pass the Nat
boundary. Its element count then supplies the index. The trial admits zero
elements and specializes up to 1,024. Larger inputs and unsupported bodies
with the same input ABI can use the generic evaluator.

The reference takes the same input, builds the checked constructor
representation and calls the original Agda entry. Warm reference calls reuse
that representation. A second comparator uses the admitted packed input
and the same guard, then counts the elements in an OxCaml loop. This
quantifies how much time comes from removing the traversal after boxing
and mapping have already been eliminated.

| Warm single call | Generic core ns | Packed scan ns | Descriptor ns |
| --- | ---: | ---: | ---: |
| Empty | 62.7 | 8.8 | 8.8 |
| 16 elements | 2,317 | 14.4 | 8.5 |
| 128 elements | 19,743 | 46.9 | 9.2 |
| 512 elements | 82,527 | 149.7 | 8.5 |
| 1,024 elements | 177,562 | 280.5 | 8.8 |

| Scope at 1,024 elements | Generic | Descriptor |
| --- | ---: | ---: |
| New source check, program preparation, validation and one call | 484.2 µs | 287.4 µs |
| Checked source, new program preparation, validation and one call | 198.3 µs | 0.623 µs |
| Prepared program, input validation and one call | 196.6 µs | 0.349 µs |
| Prepared program and retained input, 64 calls | 11.38 ms | 0.186 µs |

In the full in-process measurement, allocation fell from 2.37 MB to 1.20 MB.
For one call on retained input it fell from 1,008,033 bytes to zero after
rounding. All in-process figures are medians of nine batch means. Input
generation is outside every timer. Input validation is linear. Only calls
on a retained validated input have constant work. Publishing a new plan
also has a cost. From checked source, compiling, validating and calling on
an empty vector took 102 ns generic and 228 ns specialized.
[All times and allocations](vector.csv)

| Fresh `agx run`, 25 alternating pairs | Generic ms | Descriptor ms | Descriptor faster in pairs |
| --- | ---: | ---: | ---: |
| Empty | 3.622 | 3.716 | 12/25 |
| 16 elements | 3.713 | 3.664 | 14/25 |
| 1,024 elements | 4.019 | 3.787 | 24/25 |

These runs include argument decoding, reading the source, checking its
imports and proof, preparing the program, one call, printing and process
startup. The median paired reduction at 1,024 was 5.90%. The smaller inputs
show little separation on this host. Every process returned the expected
decimal length, empty stderr and exit status 0. [Fresh CLI samples](vector_cli.csv)

Agda 2.8.0 with `--safe --without-K --double-check` accepted the source
theorem `sound : {n : Nat} (xs : Vec Nat n) → main xs ≡ n` by induction.
The native checker accepted the same module. Separately the differential
runner compared outputs and remaining fuel at every length from 0 to
1,025, including zero and maximum representable element values. A successful
reference call spends one step for main, two for the empty cases, and three
per element for map, length and the element function. The trial charges
`3*n + 3`. It falls back to the interpreter with the original budget if fuel
or conservative depth headroom is insufficient. Tight-budget tests compare
failure class, remaining fuel and depth. The CLI with three elements and
a total budget of 740 succeeded, and at 739 both modes returned status 3.

Changing the subtraction literal kept the plan eligible. Changing the
primitive to addition or returning zero directly refused the specialization.
A new zero-returning revision returned zero through the generic route while
the earlier handle still returned its input length. Negative input was
rejected at the boundary and a type error in the source failed the full check.
The theorem proves the source equality. The HIR recognizer, representation
and resource behavior were tested executably.

## Reproduce

Use a clean checkout at `3bbb543e` with the pinned switch and the
standard-library fixture initialized. Apply [the evaluator trial](field.patch)
and [the runtime trial](vector.patch). They can also be applied separately.
From the repository root with the workspace compiler on PATH run

```sh
dune build --profile release agda-oxide/bin/agx.exe field_trial/check_runs.exe field_trial/edits.exe trial/vector_trial.exe trial/cli_runs.exe
_build/default/field_trial/check_runs.exe _build/default/agda-oxide/bin/agx.exe 9
_build/default/field_trial/edits.exe 7
agda --ignore-interfaces --double-check -i trial trial/vector.agda
_build/default/trial/vector_trial.exe controls trial/vector.agda
_build/default/trial/vector_trial.exe 9
_build/default/trial/cli_runs.exe _build/default/agda-oxide/bin/agx.exe trial/vector.agda 25
_build/default/agda-oxide/bin/agx.exe run --length-input 5,0,17 trial/vector.agda
dune runtest --profile release agda-oxide/semantics/core agda-oxide/semantics/check agda-oxide/lsp agda-oxide/jit agda-oxide/bin
```

The two fresh-process timers used the evaluator-only executable and the
combined trial executable respectively. For shape counts apply [the
profiler](profile.patch) alone on the original revision, rebuild the CLI and
run the three check workloads with `--jobs 1 --include .x/fixtures/git/standard_library/src`.
Its tab-separated stderr contains root, definition, shape number, call count
and number of bound arguments. In a separate evaluator-trial build, apply
[the allocation and fuel counter](work.patch) and measure each mode. The
last summary contains cumulative allocation through that point. Collect macOS
`/usr/bin/time -l` separately on the executable without work counters.
