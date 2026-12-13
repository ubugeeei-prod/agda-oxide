# Forty additional Agda projects

The first sweep at d421ab20 accepted 270 of 7,647 files (3.53%). At
69d05041 the same inventories reached **506 / 7,647 (6.62%)**. Each file runs in its own process with its imports and library flags.
The target is 100% in each declared inventory. Some contain old dialects,
course exercises or conflicting library descriptors. These counts measure
agx acceptance. Only the smoke entrypoints have a separate upstream check.

| Project and revision | Initial passes | Checked | Coverage |
| --- | ---: | ---: | ---: |
| [agda_prelude](https://github.com/UlfNorell/agda-prelude/tree/4230566d3ae229b6a00258587651ac7bfd38d088) | 27 | 46 / 139 | 33.09% |
| [standard_library_classes](https://github.com/agda/agda-stdlib-classes/tree/a21d7b5ed8326cbe2f10ac13bd3c6cbee12d2caf) | 34 | 41 / 98 | 41.84% |
| [standard_library_meta](https://github.com/agda/agda-stdlib-meta/tree/e0a5dd0fb46df9d056b1fe1296afec14e222a8ff) | 13 | 13 / 75 | 17.33% |
| [agdarsec](https://github.com/gallais/agdarsec/tree/28c5233e905474f3b02cb97fe410beb60364ba80) | 10 | 10 / 27 | 37.04% |
| [algebraic_graphs](https://github.com/algebraic-graphs/agda/tree/0fdb96c0233d9be83eba637f0434d0fd22aefb1d) | 6 | 6 / 12 | 50.00% |
| [agda_core](https://github.com/jespercockx/agda-core/tree/0c2d2cf3a99c9687f6aae93ab0344f18e6a60dbc) | 0 | 0 / 25 | 0.00% |
| [agda_unimath](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817) | 0 | 123 / 3071 | 4.01% |
| [type_topology](https://github.com/martinescardo/TypeTopology/tree/db9692d2733ffa5dca6256b6ad35e61cc53ccce3) | 0 | 84 / 1035 | 8.12% |
| [plfa](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116) | 16 | 16 / 26 | 61.54% |
| [one_lab](https://github.com/the1lab/1lab/tree/d45acb1d16acb2472ade6f1cfbad4ba00867ad1c) | 0 | 0 / 763 | 0.00% |
| [hott_agda](https://github.com/HoTT/HoTT-Agda/tree/1037d82edcf29b620677a311dcfd4fc2ade2faa6) | 0 | 0 / 341 | 0.00% |
| [cubical_mini](https://github.com/cmcmA20/cubical-mini/tree/fba95bc9622375fa5920851f13e7492f1adaf36e) | 0 | 0 / 546 | 0.00% |
| [stlc_to_cps](https://github.com/davdar/stlc-to-cpsf-agda/tree/3b74e3adc285783ec65ab3a368692af1fb0a9061) | 1 | 1 / 1 | 100.00% |
| [scope](https://github.com/jespercockx/scope/tree/e12c62a932d649cd452d99a67a18f39f179aa1d2) | 0 | 0 / 14 | 0.00% |
| [cedille](https://github.com/cedille/cedille/tree/78ca684859bb2c5e166d65279b0a352267138c89) | 0 | 0 / 50 | 0.00% |
| [hott_intro](https://github.com/EgbertRijke/HoTT-Intro/tree/0802dc8605fa709ff03773dcd3b25aa27a9691d2) | 13 | 13 / 50 | 26.00% |
| [learn_you_an_agda](https://github.com/liamoc/learn-you-an-agda/tree/118c5d99819c6b3c3a5e1dedfc0078c4fa8c2ece) | 2 | 2 / 2 | 100.00% |
| [hott_uf](https://github.com/martinescardo/HoTT-UF-Agda-Lecture-Notes/tree/32b7e8d3f8dc6bbf8fb729acf253f1f1beced437) | 0 | 3 / 9 | 33.33% |
| [hott_intro_agda](https://github.com/HoTT-Intro/Agda/tree/58adeebcba674ec5babf2d7790ad9b348f5c03a3) | 5 | 5 / 101 | 4.95% |
| [schmitty](https://github.com/wenkokke/schmitty/tree/6eb56061a9cee4ca4019225a79f5b3f7e0c38487) | 19 | 19 / 48 | 39.58% |
| [agda_frp_js](https://github.com/agda-attic/agda-frp-js/tree/c7ccaca624cb1fa1c982d8a8310c313fb9a7fa72) | 0 | 0 / 33 | 0.00% |
| [agda_calf](https://github.com/calfproject/agda-calf/tree/10f1ba616e1ade017e4048324ae894281379ce08) | 9 | 9 / 73 | 12.33% |
| [generic_syntax](https://github.com/gallais/generic-syntax/tree/d8d217acee9d0573001c7ec3784151ced0219a6c) | 1 | 1 / 60 | 1.67% |
| [system_f](https://github.com/sstucki/system-f-agda/tree/ea262cf7714cdb762643f10275c568596f57cd1d) | 0 | 0 / 9 | 0.00% |
| [ps_lenses](https://github.com/kztk-m/ps-lenses-agda/tree/c528a6b831fea76ce684368b7e22eb4e81961a27) | 7 | 7 / 23 | 30.43% |
| [categories](https://github.com/copumpkin/categories/tree/36f4181d751e2ecb54db219911d8c69afe8ba892) | 17 | 17 / 157 | 10.83% |
| [cs410_17](https://github.com/pigworker/CS410-17/tree/ecf7c3bbe9b468eb72578d05c7dd4dfa913dce44) | 7 | 7 / 24 | 29.17% |
| [hott_game](https://github.com/thehottgame/TheHoTTGame/tree/216c83ec24a9d17eb645f19716ede1bbdb7a0dc7) | 11 | 11 / 32 | 34.38% |
| [books](https://github.com/ice1000/Books/tree/75f300599b1d2e50b6744ba03d0b78944ab93baf) | 1 | 1 / 1 | 100.00% |
| [gentle_reflection](https://github.com/alhassy/gentle-intro-to-reflection/tree/49f9b4513f63b537ad592bfdf7dfec30686c3017) | 0 | 0 / 2 | 0.00% |
| [aopa](https://github.com/scmu/aopa/tree/a022e9108f0e603fd33165dc713645d319bfd40c) | 10 | 10 / 64 | 15.63% |
| [from_nothing](https://github.com/scott-fleischman/agda-from-nothing/tree/dab66f9bd77fc6af388744cdcd5ab12ff28896b9) | 3 | 3 / 7 | 42.86% |
| [licata_hott](https://github.com/dlicata335/hott-agda/tree/dccc6507ccd337103e738a113831422f18dd64eb) | 9 | 9 / 306 | 2.94% |
| [abstract_binding_trees](https://github.com/jsiek/abstract-binding-trees/tree/591e1a2b81ced70e09adc16ae4015072d940e049) | 8 | 8 / 101 | 7.92% |
| [club](https://github.com/InitialTypes/Club/tree/0768c862be0de7cb9db542becca6cd839993c8e7) | 24 | 24 / 75 | 32.00% |
| [cs410_14](https://github.com/pigworker/CS410-14/tree/7676555b3ddc98e42b7d8804c61cc5940ef1daf1) | 2 | 2 / 48 | 4.17% |
| [cart_cube](https://github.com/dlicata335/cart-cube/tree/f80af5cf6638c85ffda2397a8e097b3e9decac1b) | 0 | 0 / 63 | 0.00% |
| [miller](https://github.com/Saizan/miller/tree/fbc1f6f120b352521062558ca974c12afeb4bd30) | 15 | 15 / 35 | 42.86% |
| [x86_agda](https://github.com/UlfNorell/x86-agda/tree/f8fb86c255ef1e8f352bc398bf5ee08349fcc6c9) | 0 | 0 / 10 | 0.00% |
| [ial](https://github.com/cedille/ial/tree/f3f0261904577e930bd7646934f756679a6cbba6) | 0 | 0 / 91 | 0.00% |

## Reproduction

Initialize the [pinned projects](../../../fixtures/README.md#project-coverage)
and run `./x corpus --fixture type_topology --jobs 6` or repeat the fixture
argument for each name in a report. Each summary retains revisions,
arguments, timeouts, outcome counts and the SHA-256 of each per-file array.
The summaries omit the raw diagnostic streams.

- The [first 24](initial_24.json) and [remaining 16](initial_16.json)
  used the same compiler and manifest, with six and five jobs respectively.
- The [second 24](current_24.json) and [second 16](current_16.json)
  used five and eight jobs. The manifest added seven upstream smoke
  entrypoints. Both sweeps checked identical paths with the same library
  arguments. The [506 accepted paths](checked.txt) include all 270 previous
  successes. The remaining 7,141 were rejected. Neither run had an
  incomplete check.
- The [separate explicit-path run](explicit.json) at d421ab20 used
  `--no-libraries` for three projects with multiple library descriptors
  in a single directory. It accepted 6 HoTT-Agda files, 68 IAL files and
  no Cedille files. These results do not contribute to the table.

## Runtime check

Repeat the [literate import trial](../2026_12_13_literate/README.md) at
d421ab20 and after the first copattern, delimiter, instance import and
library option changes, before prefix alignment and the final TeX and
notation adjustments. The [eight pairs](pairs.csv) produced identical
output. Median wall time was 0.93 and 0.91 seconds, user time 0.88 and
0.87 seconds, peak RSS 130,441,216 and 130,433,024 bytes, and retired
instructions 7.5870 and 7.5880 billion. No speedup is inferred.

## Shared failures at 69d05041

- In agda-unimath, 2,058 checks stop at
  `foundation-core/fibers-of-maps.lagda.md:168` when deciding whether the
  constructor refl applies. Another 409 report unsupported lossy unification.
- In TypeTopology, 775 stop at `UF/Base.lagda:350` while elaborating an
  application. The checker now gets through the extra TeX closing marker
  in prose and the notation in MLTT.Sigma.
- In agda-prelude, 91 stop at `Prelude/Alternative.agda:17` when resolving
  a generalizable variable in the record's sort.

These are counts by first diagnostic. Fixing one dependency can expose
additional errors. Some repositories require a different Agda dialect
or a choice of library file. Keep those failures in the default inventory.

## Mutation tests

Run `./x mutate --timeout 8 agda-oxide/semantics/elab/options.ml agda-oxide/semantics/elab/options_test.ml`.
The [initial suite](mutations_before.txt) killed 173 of 199 mutants.
[Checking explicit option overrides and depth boundaries](mutations_after.txt)
raised that to 181, with 18 survivors and no timeouts. This is a separate
test of the option reader, excluded from the package counts.
