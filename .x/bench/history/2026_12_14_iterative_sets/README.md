# Projections of a computed family in IterativeSets

Add [one new file](checked.txt) to the [previous 793](../2026_12_14_blakers_massey/checked.txt)
for at least 794 of 1,257 files (63.17%) at Cubical f92da774.

The reference checker at 79203728 (ag2o806) stopped at 37:3 of
`Cubical/Data/IterativeSets/Universes.agda`. Compare the next local
build (ag2o807) with the same build after
[decision 1226](../../../decisions/1226_iterative_sets.md).
Recompile only the definitions and copatterns units using the same
OxCaml 5.4.0+ox flags and relink the CLI. To reproduce from source,
build `dune build -j 2 agda-oxide/bin/agx.exe` before and after the
change.

## Compatibility

From the Cubical f92da774 checkout, run at default limits.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include . Cubical/Data/IterativeSets/Universes.agda
agda --no-default-libraries -i . Cubical/Data/IterativeSets/Universes.agda
```

Reference, native, cached and projection checked all 22 definitions,
and Agda 2.8.0 accepted the module with its package flags. The
dependent `Universes/Closures.agda` still exhausted the default
checking budget in a development run.

All four evaluators and Agda 2.8.0 with
`--no-libraries --double-check` accepted the copattern specification
(90 definitions) and the reduced example (12 definitions). Each
rejected seven independent mutations. These omit a constructor or
a field, return a non-record on one branch, reuse an outer binder,
return a function where a natural is required, leave a hole in the
body or recur on the original tree. For the repeated binder Ag2O
reports a shadowing restriction and Agda reports unequal variables.
A native scratch relink also passed all 66 copattern cases and the
with-clause and copattern differential test.

## Equal-output comparison

Copy the original module to `rewritten.agda`, keep the library flags,
rename the module to `rewritten` and replace lines 37–40 with the
following clauses. This spells out the constructor split so both
builds can check the same module. Agda accepted the rewrite.

```agda
  isIterativeSet-lift-V∞ ℓ' (sup-∞ A α) = λ where
    (isEmbα , itsα) .fst →
      isEmbedding-lift-elements ℓ' α isEmbα (λ a → isIterativeSet-lift-V∞ ℓ' (α a) (itsα a))
    (_ , itsα) .snd a →
      isIterativeSet-lift-V∞ ℓ' (α (a .lower)) (itsα (a .lower))
```

Run a fresh process on macOS with an Apple M2 Max for each sample.

```sh
/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 --diagnostics compact --include . rewritten.agda
```

Use one warmup for each build, then [eight measured pairs](pairs.csv)
alternating order starting with the candidate. Output matched byte
for byte and reported 22 definitions throughout.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.56 | 0.52 | 88,309,760 | 4,813,271,803.5 |
| Changed | 0.56 | 0.53 | 88,686,592 | 4,820,348,032 |

Median wall time was unchanged. User time rose by 10 ms, peak RSS
by 368 KiB and instructions by 0.15%. These samples compare overhead
on the accepted rewrite. The original failed before reaching the
remaining declarations in the baseline.
