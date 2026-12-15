# Emitting consecutive wide record loops

Compare the native compiler at `5d7bcf076` and with
[wide-loop emission](../../../decisions/1536_native_wide_loop_emission.md).
Use Apple M5 Pro, OxCaml 5.4.0+ox and Cranelift 0.134.0. The
[runtime test](../../../../agda-oxide/jit/runtime/nat_jit_test.ml) generates
the eight-call source. For the two- and four-call variants, reduce the
number of nested `keep` applications to two or four.

Run `ag2o dump clif --nat SOURCE` and count the printed assignments and
block parameters. An assignment counts once, including comparison
extensions added by translation to CLIF. The table measures emitted IR
before Cranelift optimizes it.

| Calls | Compiler | Assignments | Block parameters | Dump bytes |
| ---: | --- | ---: | ---: | ---: |
| 2 | Baseline | 1,635 | 129 | 57,432 |
| 2 | Candidate | 196 | 129 | 9,349 |
| 4 | Candidate | 380 | 257 | 17,972 |
| 8 | Candidate | 748 | 513 | 35,840 |

Run `ag2o run --nat INPUTS SOURCE`, then
`ag2o build --nat -o RUNNER SOURCE` and `./RUNNER INPUTS` on the same inputs.
For two, four and eight calls, both candidate commands print each input
unchanged for 0, 1, 5 and 2,048, 1,024 or 512 respectively. The baseline
JIT also passes the two-call batch. It exits 70 at four and eight calls
with a native shape or command-buffer error. Both candidate commands exit
3 and print no results when a batch begins at zero and ends one input
above its fuel boundary. The Agda 2.8.0 reference checks
`main 0 ≡ 0`, `main 1 ≡ 1` and `main 5 ≡ 5` by reflexivity.
