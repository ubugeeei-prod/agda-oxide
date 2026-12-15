# Registration of record instance fields

## Controls

Agda 2.8.0 with `--no-libraries --double-check` and four Ag2O evaluation
modes (reference, cached, native and projection) agreed on 25 small
controls with fatal warnings. Nine accepted and sixteen failed. They
cover module members including copatterns, bad bodies and classes,
field result types, opening a projection through a re-export, hiding it,
qualified operator displays and the direct non-eta exception.
A separate `instance constructor mk` accepted by Agda still stops here
on an undecided record directive warning under `-Werror`.

The reduced `Core.Trait.Num` copy keeps all 56 definitions. Replace
the module name with `Core.Trait.NumFull` and replace the import of
`Core.Data.Int` with the following narrower dependencies.

```agda
open import Core.Data.Int.Type public
module Int where
  open import Core.Data.Int.Base public using (add; sub; mul; negate; abs)
```

Before direct non-eta expansion the reduced copy failed to resolve
`Num` in the member of `Neg`. Afterwards all four modes and Agda
accepted it. The original imported `Core.Kan` and remained blocked on a
path endpoint at 1ca00643. The reduced copy contributes no package
coverage.

At 1ca00643 with the registration optimization, four additional
mixed-block controls agreed across all modes and upstream. Applying a
record module exposes either member of a grouped instance signature
when selected, while each of the adjacent ordinary fields leaves the
goal unsolved. Native checks passed for 106 instance, 45 record, 25
warning and 103 pragma cases, both differential tests and `@lint`.
The candidate specification containing `projects-receiver` passed Agda
double checking and all four modes (136 definitions).

## Cost

Use Dune's `agda-oxide/bin/agx.exe` on a shared Apple M2 Max with
OxCaml 5.4.0+ox. Each process includes imports and runs with default
limits. Use the source directory as `ROOT` for the generated controls
and Kitcat's `src` for `Core/Trait/Map.lagda.md`.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode reference --include "$ROOT" "$ROOT/$FILE"
```

Start each generated file with `{-# OPTIONS -Werror #-}` and a type
`data B : Set where` with constructor `yes : B`. Generate twelve
records `R0` through `R11` of type `Set`. Give each a single
`field instance` block containing `p0 : B` through `p63 : B` on
separate lines. For the ordinary case use `field` instead. For overlap
use `field` with each signature written `overlap {{p0}} : B`, etc.
Agda accepted all three files. Every Ag2O run reported 794 definitions
on these files and 14 on Map. Within each comparison, output matched
byte for byte in A, B, B, A order. All rows took 0.01 s wall per run,
except one first launch noted below.

| Comparison | Input | A instructions | B instructions | A peak RSS bytes | B peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| Class check | Instance | 99482690, 99284990 | 95349728, 95396679 | 15597568, 15597568 | 15958016, 15974400 |
| Direct expansion | Map | 122402498, 121603156 | 121771896, 121750357 | 21020672, 21020672 | 21037056, 21037056 |
| Carry role, first pair | Instance | 95933551, 95466264 | 111600074, 94289388 | 15958016, 15958016 | 15679488, 15679488 |
| Carry role, repeat | Instance | 95700337, 95665645 | 94338694, 94303769 | 15958016, 15974400 | 15663104, 15663104 |
| Carry role | Overlap | 116753015, 116600620 | 111204487, 111026200 | 16138240, 16138240 | 16121856, 16121856 |
| Carry role | Ordinary | 93301549, 93554512 | 93356367, 93330811 | 15515648, 15499264 | 15482880, 15482880 |

The first two comparisons used the isolated patch series on f4347ec0.
Compare member registration alone with adding the projection class
check and name index, then add the qualified display check before
comparing the direct expansion rule. Class checking with the index
saved instructions but increased peak RSS by up to 376,832 bytes.

The remaining comparisons use 1ca00643 before and after carrying
registration directly. B's first launch took 0.65 s and raised the
first pair's average instruction count. In the repeat it retired about
1.4% fewer instructions with 311,296 fewer bytes of maximum RSS. The
overlap case retired 4.8% fewer instructions. Ordinary field counts
were within 0.1% on average. These short wall times cannot establish
a timing improvement.
