# Reusing closed operands in Boolean-indexed arithmetic

Compare release builds of `ff0fa3d9` and that revision with the operand
optimization on macOS 26.0 arm64 with pinned OxCaml 5.4.0+ox. Both use the
same benchmark driver. Each row is the median of twelve batch means after
one discarded round, with variant and workload order reversed on alternating
rounds. Times include checking the tagged result on every iteration.
Bytes are OCaml heap bytes per iteration rounded to the nearest byte.

The frame fixture computes the end of one or two 640 × 480 RGB frames after
a 54-byte header. Both Boolean arms use the same closed frame size. Agda
2.8.0 accepts `refl` at both expected outputs, 921654 and 1843254, with
`--double-check`. The offset stress case applies two different operations
to the same 96-definition chain. The distinct control references the last
two different declarations of that chain.

| Workload | Iterations | Before ns | After ns | Before B | After B | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `nat-frame` | 131,072 | 270.7 | 178.4 | 392 | 320 | 12/12 |
| `nat-offsets` | 32,768 | 1,279 | 704 | 392 | 320 | 12/12 |
| `nat-distinct` | 32,768 | 1,284 | 1,244 | 392 | 320 | 10/12 |
| `nat-branches` (two literals) | 262,144 | 102.1 | 82.6 | 392 | 320 | 12/12 |
| `nat-split` (one chain and one literal) | 32,768 | 686.8 | 651.2 | 392 | 320 | 9/12 |
| `nat-shared` (one unsplit chain) | 32,768 | 642.8 | 651.2 | 272 | 272 | 4/12 |
| `nat-literal` (one unsplit literal) | 262,144 | 76.6 | 76.3 | 272 | 272 | 6/12 |
| `known` (mixed result family) | 131,072 | 89.9 | 89.5 | 384 | 384 | 7/12 |
| `multiply` (closed entry) | 131,072 | 64.2 | 65.4 | 104 | 104 | 2/12 |
| `chain` (closed entry) | 16,384 | 1,451 | 1,427 | 104 | 104 | 6/12 |
| `nat-frame-source` (fresh source check and specialization) | 160 | 190,752 | 189,609 | 838,553 | 838,481 | 7/12 |

Median paired reductions were 30.21% for the frame and 44.42% for the
common chain. Fresh in-process source checking dominates the frame workload.
An initial heap-slot trial allocated 432 B on the distinct control, with a
1.75% paired slowdown. The stack slot also serves misses without allocating
a saved tuple. [Production samples](specialize.csv) · [Heap-slot pilot](heap_slot.csv)

A separate comparison isolates the two changes. Both builds share the checked
Nat layout and traversal state. The control lowers each arm with `emit_nat`
in sequence. Adding the operand slot reduced the frame case from 244.6 to
180.1 ns and the shared chain from 1,247.5 to 694.1 ns, faster in all twelve
pairs for each. The distinct chain changed from 1,253.5 to 1,264.6 ns and
the two literals from 80.2 to 82.4 ns. All four cases allocated 320 B in
both builds. The heap savings come from sharing the layout and traversal.
[Layout-only comparison](layout.csv)

In fresh CLI processes the frame input false took 3.619 and 3.680 ms, with
the candidate faster in 12/31 pairs. True took 3.717 and 3.753 ms, faster
in 13/31 pairs. These times include process startup, source checking and
printing. Both variants returned the expected decimal Nat. [CLI samples](cli.csv)

## Replay

Use separate checkouts and copy the candidate's `.x/bench/bench.ml` to the
baseline. In each checkout build `.x/bench/bench.exe` and
`agda-oxide/bin/agx.exe` with `dune build --profile release`. Run each row with
`_build/default/.x/bench/bench.exe jit-trial WORKLOAD ITERATIONS`.
For the CLI, save the `jit_trial` header, frame definitions and equations as
`trial.agda` and run `_build/default/agda-oxide/bin/agx.exe run --arg true trial.agda`
and the corresponding false command. Alternate input and variant order,
discard the first round and collect 31 paired observations per input.
