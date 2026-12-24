# Keep expensive proofs that tactics build as calls

[Decision 3862](../../../decisions/3862_named_tactic_proofs.md) stores the call that a
tactic gives a proof hole when computing it takes more than 65,536 steps. A is
`ec3b6fb70` and B adds the change.

## Steps

The least step budget that accepts a macro that fills a hole with a proof of
2^17 or 2^18 calls:

| Module options and hole | A | B |
| --- | ---: | ---: |
| cubical, lossy, path | 3,149,414 | 263,214 |
| cubical, path | 4,321,289 | 263,977 |
| cubical, path, used by a type | 10,009,765 | 79,727 |
| cubical, path, unused parameter | 2,221,679 | 280,762 |
| lossy, equality | 395,202 | 73,433 |
| ordinary inference, equality | equal | equal |
| data instead of a proof | equal | equal |

One `solve!` in `Localisation/Base` needs about 0.36 million steps instead of 24.5
million. Whole Cubical modules:

| Module | A | B |
| --- | ---: | ---: |
| `Algebra/Determinant/Base` | 76.0M | 26.0M |
| `AlgebraicGeometry/ZariskiLattice/Base` | 24.7M | 17.9M |
| `AlgebraicGeometry/ZariskiLattice/UniversalProperty` | 24.7M | 17.7M |
| `Algebra/CommRing/RadicalIdeal` | 20.5M | 8.8M |
| `Algebra/CommRing/BinomialThm` | 20.5M | 8.6M |

## Coverage

`Algebra/Determinant/Adjugate` now passes, and upstream Cubical `f92da774` reaches
1,072 of 1,257 modules. The total of the 52 pinned projects leaves upstream Cubical
out and stays at 8,555 of 12,343.

| Recheck | Result |
| --- | --- |
| Recorded Cubical modules, through the 218 that no other one imports | 218 of 218 |
| Five additional projects, 1,908 recorded modules through 228 | 228 of 228 |
| Every agda-categories module | 501 of 502, `Fubini` fails as before |
| 211 files of all projects | same output, except one that A finishes just within the 100 s limit |
| Native test suites under `agda-oxide/semantics` | all pass |

The agda-categories and 211-file runs used a build that marked these solutions in a
separate field. Run side by side, the one file that differs,
`SymmetricMonoidalFunctors`, passes with both builds in 104 and 105 s of CPU.

## Time and memory

- `ZariskiLattice/UniversalProperty` takes 17.2 s of CPU instead of 25.8 s and 1,177 MB
  instead of 1,868 MB.
- The 218 Cubical modules use 155,681 MB of peak memory in total instead of
  159,752 MB. `ZCohomology/Groups/SphereProduct` uses 5% more, 1,340 MB instead of
  1,273 MB, in the same time.
- Their CPU time sums to 2,491 s instead of 2,398 s. This run always started B
  first, while more processes were running. The large modules that looked slower,
  such as `FreeGroup/NormalForm`, take the same time when A and B run side by side.
- 28 files without such macros need 0.01% more instructions in total, and at most
  0.08% more.
