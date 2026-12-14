# Carrying the result of a record fold

[Decision 1377](../../../decisions/1377_record_folds.md) · [Samples](samples.csv)

## Workload

Save this as `sample.agda`. Each step reads both old fields before it
replaces either one. The encoding separates the two answers throughout
the admitted range.

```agda
module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor pair
  field
    fst : N.Nat
    snd : N.Nat

next : Pair → Pair
next p = pair (Pair.snd p) (N.suc (Pair.fst p))

fold : N.Nat → Pair
fold N.zero = pair 0 1
fold (N.suc k) = next (fold k)

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 4096 (Pair.fst p)) (Pair.snd p)

main : N.Nat → N.Nat
main n = encode (fold n)
```

For a tail-recursive control replace `fold` with the following definition
and use `main n = encode (walk (pair 0 1) n)`.

```agda
walk : Pair → N.Nat → Pair
walk p N.zero = p
walk p (N.suc k) = walk (next p) k
```

## End-to-end measurements

Use the pinned OxCaml 5.4.0+ox on Apple M2 Max with the default Dune
profile. Build `agda-oxide/bin/agx.exe` on `a99ae9a0` and with the
record lowering changes. The baseline rejected the
fold. For each accepted program, run `ag2o build --nat -o app sample.agda`
and `ag2o build object --nat sample.agda > sample.o`. Compare `./app INPUTS`
and `ag2o run --nat INPUTS sample.agda` under `/usr/bin/time -lp` using the
default erased front end. Supply 0 through 4,095 as one comma-separated
argument. Every invocation printed exactly the 4,096 expected lines of
4096 × ⌊(n + 1) / 2⌋ + ⌊n / 2⌋ + 1.

Warm up in round 0, then take eight rounds, alternating the order
before, after, fold with its reverse. Run the linked program before
the JIT command in each pair. These are medians on a shared host.
The command includes checking, compilation, execution and output.
The linked process excludes the cost of building the executable.

| Program | Object bytes | Linked instructions | Linked peak RSS bytes | JIT command instructions | JIT peak RSS bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tail before | 600 | 294,354,986.5 | 1,400,832 | 398,095,549.5 | 13,893,632 |
| Tail after | 600 | 294,292,658 | 1,392,640 | 397,743,539.5 | 13,901,824 |
| Fold | 576 | 210,360,011 | 1,409,024 | 330,951,685 | 13,869,056 |

The control's host object stayed byte-identical. Its median retired
instruction count changed by less than 0.09% on either path. On this
example the fold retired 28.5% fewer instructions linked and 16.8%
fewer through the JIT command than the equivalent tail program on the
same build. Its linked peak RSS was 16,384 bytes higher. These figures
compare two source programs and do not predict a general speedup.

## Checks

Agda 2.8.0 double checked 14 equalities for the sample. The JIT, linked executable
and C host agreed for all 4,097 successful inputs including 4,096.
Input 4,097 exhausted the budget. The C host then returned 4,097 for
input 1. The command and executable produced no partial output on the
failing batch. The host object had SHA-256
`b6998b7c2fc040b1d0e2f860f0fd9b909bee97c6d6d4f62e857d6cca0c3568ce`.
The [command test](../../../../agda-oxide/bin/agx_test.ml) keeps the
source, independent C loop and checks together.
