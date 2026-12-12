# Reusing successor-indexed vector projections

The pinned standard library defines `Data.Vec.Base.length {n = n} _ = n`.
Its `head` splits a nonempty vector once. A program selecting between these
two functions can return the supplied element count or head. A checked
case-tree plan represents those outcomes, including the implicit arguments
inserted by elaboration. This complements the earlier experiment that
eliminated a traversal from a recursive user definition of length.
[Previous experiment](../2026_12_12_projection_and_vector_length/README.md)

## Standard-library program

The source imports the actual `Data.Vec.Base` at fixture revision `2a5a0de`.

```agda
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false xs = length xs
main true xs = head xs
```

The native checker and Agda 2.8.0 with double checking accept the same two
`refl` witnesses on `7 ∷ 2 ∷ 0 ∷ []`. The release CLI prints `3` for
`--arg false --vector 7,2,0` and `7` for true. The previous backend
accepted this module for checking and declined its runtime entry.

The boxed comparator calls the real checked entry in the reference kernel.
Both implementations check each natural in the fresh input. The boxed
implementation constructs the Agda constructor spine once per preparation.
The descriptor implementation prepares a new JIT session and handle.
Retained calls reuse their respective inputs and alternate the Boolean.
The first element is the largest representable machine Nat. Every timed
call checks its answer. Each row is a median of seven batch means.

| Length | Scope | Boxed core | Descriptor |
| ---: | --- | ---: | ---: |
| 1 | Validate, prepare and call | 96.7 ns | 290.2 ns |
| 16 | Validate, prepare and call | 181.7 ns | 296.8 ns |
| 1,024 | Validate, prepare and call | 7.286 µs | 0.613 µs |
| 1,024 | Call on retained input | 91.6 ns | 5.86 ns |
| 1,024 | Load imports, check source, prepare and call | 26.71 ms | 26.72 ms |

At 1,024 elements the retained boxed path allocated 720 OCaml bytes per call.
The prepared descriptor used zero bytes per call after rounding. The generic
kernel already reads the implicit length in constant time on a retained
vector. Repeated execution saves kernel application, projection and result
construction. A fresh complete import check dominates both results. These
calls measure a program composed from actual library definitions. They do
not measure the frequency of that composition in application traffic.
[Standard-library samples](library.csv)

## Existing JIT path

Release builds used the pinned OxCaml 5.4.0-ox9 on the same Apple M4 Max,
macOS 26.0 arm64. The baseline was `e1834bdd` with the same benchmark
driver. The candidate adds the new runtime implementation to that revision.
Both ran the existing selector returning zero or the vector head. Twelve
paired rounds reversed variant and workload order, after one discarded
round. The timings include the harness's check of the typed result.

| Operation | Baseline ns | Descriptor ns | Baseline B | Descriptor B |
| --- | ---: | ---: | ---: | ---: |
| Fresh session, prepare and call | 4,177 | 144 | 872 | 664 |
| Bind inputs with changing heads and call | 2,071 | 14.6 | 388 | 80 |
| Bind equal heads across lengths 1 and 4,096 and call | 19.3 | 18.0 | 48 | 32 |
| Call an existing handle | 15.7 | 13.9 | 16 | 0 |
| Check source, validate 1,024 elements, prepare and call | 193,037 | 186,831 | 838,154 | 837,970 |

The changing-head workload replaces the head every second call and exercises
both Boolean values on each head. Both variants warm their session once.
The candidate reuses the checked projection functions when results change.
Repeated calls select between the two already tagged values. Two scalar
controls still materialize native code for varying scalar selections. Fresh
scalar preparation and call measured 3,982 and 4,081 ns. Scalar lookup and
call measured 11.48 and 11.85 ns with 32 B in both builds. The first trial
allocated 136 B on a scalar lookup. Moving cache publication out of the
hit path removed those additional allocations. [Prepared and scalar samples](prepared.csv)

## Fresh CLI

Both executables read the same source file and receive the same decimal
argument, whose first element is 7 and whose remaining elements are 19.
Argument generation precedes timing. The timer covers a fresh process,
argument decoding, file reading, source checking and printing. The driver
requires exit status zero, empty stderr and result 7. It reverses order
over 31 paired rounds after one discarded round.

| Number of elements | Baseline ms | Descriptor ms | Median paired change | Descriptor wins |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 3.318 | 3.381 | +1.99% | 10/31 |
| 1,024 | 3.342 | 3.349 | −0.24% | 18/31 |
| 32,768 | 4.034 | 3.525 | −13.08% | 31/31 |

Decimal input still requires a linear scan. The new decoder validates digits
and representability before multiplication, counts elements and retains
the first number. It eliminates per-element substrings, lists and the full
array from this CLI path. Allocation of the OS argument string is common
to both variants. [CLI samples](cli.csv)

## Reproduce

Use separate clean checkouts for baseline and candidate. In the baseline
checkout at `e1834bdd`, copy the candidate's `.x/bench/bench.ml` to enable
the identical workloads. In a second checkout at that same revision, also
copy the JIT files and `agda-oxide/bin/cli.ml` from the commit that added
this optimization. Initialize the pinned standard-library fixture. Apply
[the measurement harness](measurement.patch) in the candidate checkout. The
patch exposes the checked arena only in the measurement build so the boxed
oracle can apply the identical checked entry.

Build `agda-oxide/bin/agx.exe` and `.x/bench/bench.exe` with
`dune build --profile release` in each checkout. In the candidate also build
`trial/rounds.exe` and `trial/projection.exe`. With BASE and CANDIDATE set
to the respective absolute `_build/default` paths, run from the candidate

```sh
"$CANDIDATE/trial/rounds.exe" bench "$BASE" "$CANDIDATE" trial/head/test.agda
"$CANDIDATE/trial/rounds.exe" cli "$BASE" "$CANDIDATE" trial/head/test.agda
"$CANDIDATE/trial/projection.exe" trial/test.agda "$PWD/.x/fixtures/git/standard_library/src"
agda --double-check -i trial -i .x/fixtures/git/standard_library/src trial/test.agda
```
