# Standard library division wrappers

[Decision 1308](../../../decisions/1308_irrelevant_arguments.md) · [Samples](samples.csv)

`wrapped.agda` uses `_/_` and `_%_` from the standard library at
`2a5a0dec` (v2.4). `direct.agda` calls the builtins with the same
arguments. Before this change the backends refused the wrapped program.

```agda
module wrapped where
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _/_; _%_)

main : ℕ → ℕ
main n = (n / 10) * 100 + n % suc (n % 10)
```

```agda
main n = N._+_ (N._*_ (N.div-helper 0 9 n 9) 100)
  (N.mod-helper 0 (N.mod-helper 0 9 n 9) n (N.mod-helper 0 9 n 9))
```

Pass `--include .x/fixtures/git/standard_library/src` to `ag2o run`,
`ag2o build` and `ag2o build object`. The inputs are 0, 1,000,003, …,
4,095 × 1,000,003. Every run matched the expected output byte for byte.
The build was on top of `9cc3b2dc` on a loaded Apple M2 Max with OxCaml
5.4.0+ox and Cranelift 0.134.0. Linked executables ran eight alternating
rounds in each order under `/usr/bin/time -lp`, and `ag2o run` six
alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| wrapped | 680 | 19,480,974 | 327,076,525 | 19,259,812 |
| direct | 592 | 19,363,989 | 57,703,876 | 5,669,236 |

The linked wrapper retired 0.60% more instructions. Its object keeps
the split on the divisor and its successor. Most of the difference in
`ag2o run` comes from checking the imported standard library modules,
not from code generation. Linked peak memory was 1,081,656 bytes for
both programs.
