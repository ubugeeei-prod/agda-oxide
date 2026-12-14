# Division by a literal in natural functions

[Decision 1290](../../../decisions/1290_literal_division.md) · [Linked samples](linked.csv) · [JIT samples](jit.csv)

## Workload

Both programs return their input as ten times the quotient plus the
remainder by 10. `recursive.agda` copies the defining equations of the
two helpers without a `BUILTIN` pragma. Both backends already compiled
it as two tail loops, each taking n steps for input n.

```agda
module recursive where
import Agda.Builtin.Nat as N

div : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
div k m N.zero j = k
div k m (N.suc n) N.zero = div (N.suc k) m n m
div k m (N.suc n) (N.suc j) = div k m n j

mod : N.Nat → N.Nat → N.Nat → N.Nat → N.Nat
mod k m N.zero j = k
mod k m (N.suc n) N.zero = mod 0 m n m
mod k m (N.suc n) (N.suc j) = mod (N.suc k) m n j

main : N.Nat → N.Nat
main n = N._+_ (N._*_ (div 0 9 n 9) 10) (mod 0 9 n 9)
```

`builtin.agda` calls the checked helpers from `Agda.Builtin.Nat` instead.
The baseline refused it with "expected a saturated explicit natural
function".

```agda
module builtin where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N._*_ (N.div-helper 0 9 n 9) 10) (N.mod-helper 0 9 n 9)
```

The input is the comma-separated list 0 through 2,047, the most the two
loops allow within 4,096 steps per input. Every run printed 0 through
2,047 on separate lines and matched the expected file byte for byte.

## Procedure

Build `agda-oxide/bin/ag2o.exe` with `--profile release` at `363e8884`
(before) and with this change (after). The host was a loaded Apple M2
Max with OxCaml 5.4.0+ox and Cranelift 0.134.0. Link each program with
`ag2o build --nat -o PROGRAM FILE`. Warm each executable once, then run
seven rounds in the order before, after, builtin and seven in reverse
order under `/usr/bin/time -lp`. Run `ag2o run --nat INPUTS FILE` five
times per configuration in alternation after one warm run. The JIT
command includes checking the source. Each table cell is a median.

The two builds emit byte-identical 864-byte objects for the recursive
program. The builtin program emits a 448-byte object. Its machine code
computes the quotient once with a multiply-high by a magic constant and
derives the remainder with one multiply-subtract. It has no division
instruction and no trap site.

## Linked executables

| Program | Build | Runs | Instructions retired | Peak memory bytes |
| --- | --- | ---: | ---: | ---: |
| recursive | before | 14 | 193,206,972 | 1,048,888 |
| recursive | after | 14 | 193,533,101 | 1,057,080 |
| builtin | after | 14 | 14,555,944 | 1,048,888 |
| builtin, input 0 only | after | 5 | 12,027,521 | 1,032,504 |
| recursive, input 0 only | after | 5 | 11,880,451 | 1,048,888 |

A single-input run retires about 12.0 million instructions for process
startup, argument parsing and output. Subtracting it, the builtin
program used about 2.5 million instructions for 2,048 inputs and the
recursive one about 181 million. Whole-process instructions fell 92.5%.
The recursive control's medians differ by 0.17% with identical machine
code. Peak memory differs by one 16 KiB page between samples.

## JIT through `ag2o run`

| Program | Build | Runs | Instructions retired | Peak memory bytes |
| --- | --- | ---: | ---: | ---: |
| recursive | before | 5 | 247,253,372 | 6,111,616 |
| recursive | after | 5 | 246,745,134 | 5,996,904 |
| builtin | after | 5 | 69,684,717 | 5,472,640 |

Checking, lowering, Cranelift compilation and 2,048 calls together
retired 71.8% fewer instructions with the builtin helpers. Peak memory
fell 8.7% compared with the control after the change. The control's
instruction medians differ by 0.21%. CPU times were at the 10 ms
resolution of `time` and are omitted.
