# Grouped interval binders and path constructors

On unchanged Cubical f92da774, `GroupStructure.agda` first failed at
182:29. Delaying the grouped lambda reached 281:11. Exposing the
constructor reached the local abstract signature at 456:5. Run
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/EilenbergMacLane/GroupStructure.agda`.
These advances alone do not count as a checked module.

Agda 2.8.0 with `--double-check` and Ag2O in reference, cached, native
and projection modes agreed on all 16 reduced controls for
[decision 1163](../../../decisions/1163_grouped_path_applications.md).
Seven checked and nine failed. The positive grouped example exhausted
the checking budget with `--max-steps 500` and reported a resource error.

## Equal-output controls

Compare dea0778a with the same build plus the two changes using the
pinned OxCaml compiler on Apple Silicon. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE`
once per binary to warm up and then in seven alternating pairs,
changed first on odd pairs. Other verification ran concurrently.
Each pair produced identical output. Agda 2.8.0 checked both inputs.

Use the [expression tests](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
with their options and imports. Keep the common definitions once.

* [grouped.agda](grouped.csv) uses the grouped path lambda example in
  module `grouped`. Repeat the signature and body of `test` with suffixes
  0 through 319, using
  `choose {zero ≡ zero} (λ p i → id (p i)) refl q` for 323 definitions.
* [interior.agda](interior.csv) uses the returned path constructor
  example in module `interior`. Omit `refl` and repeat the signature and
  body of `goal` with suffixes 0 through 319. Use target `edge n i`
  and body `goal n i j = edge n i` for 326 definitions.

| Input | Build | Median wall s | Median user s | Median peak RSS bytes | Median instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Grouped | Baseline | 0.03 | 0.02 | 21,430,272 | 221,135,011 |
| Grouped | Changed | 0.04 | 0.02 | 21,348,352 | 222,896,061 |
| Interior | Baseline | 0.02 | 0.01 | 20,561,920 | 180,559,342 |
| Interior | Changed | 0.03 | 0.02 | 20,529,152 | 179,945,761 |

Median wall time increased by one timer tick on both inputs. Median
instructions increased by 0.80% on the grouped lambdas and fell by
0.34% on the constructor interiors. Median peak RSS fell by 80 KiB
and 32 KiB respectively.
