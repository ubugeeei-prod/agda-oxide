# Late inference of Setω domains

For [decision 1205](../../../decisions/1205_unused_domain_sort.md)
compare a18f6fcb and the omitted-domain change on the pinned OxCaml
compiler on Apple Silicon. Use agdarsec 28c5233e with standard-library
2a5a0dec. On unchanged `Text/Parser/Monad.agda` the baseline rejects
the declaration at 125:13. The changed build checks 162 definitions
in reference, native, projection and cached modes. Equality efb85fca
advances from 202:8 to a separate error at 630:26.

For an equal-output comparison, copy the agdarsec `src` directory to
`typed`. In the copy of `Text/Parser/Monad.agda`, insert
`open import Data.Nat.Base using (ℕ)` immediately before the import
of `Data.Char.Base`. Replace `∀ Tok Toks recTok` on the type of
`param` with `∀ (Tok : Set≤ l) (Toks : ℕ → Set≤ l) recTok`.
Keep the last binder inferred. No fixture changes are required.

Run fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include STD_SRC --include typed typed/Text/Parser/Monad.agda`.
All [five alternating pairs](pairs.csv) produced byte-identical
output for 162 definitions. The changes in median time are at the
timer's displayed precision and give no evidence of a speedup.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.78 | 0.77 |
| User seconds | 0.72 | 0.71 |
| Peak RSS bytes | 143,704,064 | 143,753,216 |
| Instructions | 6,379,484,945 | 6,389,391,857 |

Peak RSS rose 0.03% and instructions rose 0.16%. All 94 native metas
tests and the level differential passed. Agda 2.8.0 with
`--double-check` and all four evaluator modes accepted the local
`metas.agda` specification and agreed on two positive and five
negative controls.

| Input or build | SHA-256 |
| --- | --- |
| Typed control | `c746df72b1afbd449a526708013c33da8b91c088d8f3e3edc10fb21496ea1770` |
| Baseline | `060dc800736aadd54e20e497b3b8670f283b191e4b099f3ed22b3eccd1f832a7` |
| Changed | `4f3e5c5df2833b464a5547cb43f8ab3d560d02e8ba4801af0d6de0f4560c22d1` |
