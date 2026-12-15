# The range constant in a native object

Compare `2a96031b7` and [range constant sharing](../../../decisions/1556_native_entry_range_constant.md)
on Apple M5 Pro with OxCaml 5.4.0+ox and Cranelift 0.134.0. The
[runtime regression](../../../../agda-oxide/jit/runtime/nat_jit_test.ml)
generates seven calls to a tail loop. Each call carries two records, its
countdown natural, and the Boolean that alternates swapping the records.
Use records of 28 fields for the regression, or 27 for the control.

Count assignments and block parameters in
`ag2o dump clif --nat --max-dump-bytes 1048576 SOURCE`. One comparison
can emit an assignment for its Boolean conversion as well as the
comparison itself.

| Fields per record | Compiler | Assignments | Range constants | Block parameters | Dump bytes |
| ---: | --- | ---: | ---: | ---: | ---: |
| 27 | Baseline | 1,629 | 16 | 400 | 60,771 |
| 27 | Candidate | 1,614 | 1 | 400 | 60,090 |
| 28 | Candidate | 1,663 | 1 | 414 | 61,959 |

On the 28-field source, the baseline JIT and both candidate execution
paths print 0, 42, 42, 3, 4 and 42 for inputs 0, 1, 2, 3, 4 and 585.
The baseline object build exits 70. The candidate emits a 15,128-byte
object. The linked file and JIT reject the batch `0,586` with status 3
and no standard output.

The object export `agx_entry_nat` returns −1 for −1, the smallest
signed 64-bit word, 2⁶², and the largest signed 64-bit word. Input 586
returns −2 for exhausted recursion. Agda 2.8.0 checks
`main 585 ≡ 42` and `main 586 ≡ 42` by reflexivity.
