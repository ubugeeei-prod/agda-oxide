# Division by a runtime divisor

[Decision 1297](../../../decisions/1297_runtime_division.md) · [Samples](samples.csv)

## Workload

Each input n is divided by d = (n mod 10) + 1, a divisor that depends
on the input. Both programs print 100 times the quotient plus the
remainder. `copied.agda` copies the defining equations of both helpers
without a `BUILTIN` pragma, so each division runs as a tail loop of n
steps. Before this change it was the only accepted form. The builtin
form below was refused with "expected a literal natural divisor".

```agda
module runtime where
import Agda.Builtin.Nat as N

f : N.Nat → N.Nat → N.Nat
f d n = N._+_ (N._*_ (N.div-helper 0 d n d) 100) (N.mod-helper 0 d n d)

main : N.Nat → N.Nat
main n = f (N.mod-helper 0 9 n 9) n
```

`copied.agda` uses the same `f` and `main` with local `div` and `mod`
functions defined by the three clauses of each builtin. The inputs are
0 through 1,364. The copied program spends three loops of about n steps
per input, which reaches the 4,096-step budget at 1,365. Every run
matched the expected output byte for byte.

## Procedure

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`49b05018` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. Link both programs with `ag2o build --nat -o`. Warm each once,
then run eight alternating rounds in each order under
`/usr/bin/time -lp`. Run `ag2o run --nat` six times per program in
alternation. That command includes checking. Each cell is a median.

The builtin object is 3,536 bytes and the copied one 1,064 bytes. The
quotient and remainder share one restoring sequence. Its AArch64 body
has about 800 instructions, none of them a division or a trap.

## Results

| Path | Copied loops | Runtime builtin | Change |
| --- | ---: | ---: | ---: |
| Linked, instructions retired | 130,684,229 | 15,137,755 | −88.4% |
| Linked, one input only | 12,087,026 | 12,158,598 | +0.6% |
| `ag2o run`, instructions retired | 170,076,341 | 83,079,711 | −51.2% |
| Linked, peak memory bytes | 1,032,504 | 1,048,888 | +1.6% |
| `ag2o run`, peak memory bytes | 6,201,764 | 6,463,896 | +4.2% |

After subtracting the single-input run, the builtin program retired
about 2,180 instructions per input and the copied loops about 86,900.
The JIT spends more on compiling the longer native body, which accounts
for the higher peak memory. CPU times stayed at the 10 ms resolution of
`time` and are omitted.
