# Lambda pattern field checking

Build `agda-oxide/bin/ag2o.exe` from a18f6fcb (base1202) and with the
[field relevance change](../../../decisions/1202_irrelevant_lambda_fields.md)
(fix1202b). The [samples](controls.csv) use OxCaml 5.4.0+ox on Apple
Silicon macOS, agdarsec 28c5233 and standard-library 2a5a0dec0. For
each input, run five pairs in fresh processes with alternating order.
Use `/usr/bin/time -lp ag2o check --diagnostics compact --include A --include S FILE`
with A and S set to the respective source roots. Successful stdout
matched byte for byte in every pair.

| Input | Definitions | Median wall s before / after | Median user s before / after | Median peak RSS bytes before / after |
| --- | ---: | ---: | ---: | ---: |
| S/Data/Nat/Primality.agda | 97 | 1.07 / 1.05 | 1.00 / 0.99 | 178,618,368 / 178,405,376 |
| A/Text/Parser/Success.agda | 17 | 0.44 / 0.43 | 0.40 / 0.40 | 101,449,728 / 101,466,112 |

Primality exercises a lambda pattern with an omitted irrelevant
instance field. Success defines operations over the parser record.
Its median peak RSS grew by 16,384 bytes. The small timing changes
fall within run-to-run variation.

In separate checks of unchanged agdarsec roots, all four previously
stopped at Text.Parser.Combinators line 129. The new runs completed
more work. The following single wall times document the outcomes.

| Module | Definitions after | Wall s before / after |
| --- | ---: | ---: |
| Text.Parser.Combinators | 158 | 0.45 / 0.46 |
| Text.Parser.Combinators.Numbers | 80 | 1.06 / 1.09 |
| Text.Parser.Combinators.Char | 104 | 1.07 / 1.10 |
| Text.Parser.JSON | 97 | 1.07 / 1.14 |

Running all four together with `--jobs 2` returned the same counts.
Combinators reports an upstream deprecation warning for any. Both
builds still reject Text.Parser and Text.Parser.Polymorphic at line
125 of Text.Parser.Monad.
