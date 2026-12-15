# Fast integer comparisons

[722 earlier files](../2026_12_13_index_tags/README.md) and the
eight originals below give at least 730 of 1,257 modules (58.07%)
on Cubical f92da774. Agda 2.8.0 and Ag2O each checked the files
with the library options. Run
`ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.
A module importing all eight also passed in reference, native,
projection and cached modes at default limits.

| Path | Definitions |
| --- | ---: |
| Cubical/Data/Fast/Int/Order.agda | 164 |
| Cubical/Relation/Binary/Order/Loset/Instances/Fast/Int.agda | 15 |
| Cubical/Relation/Binary/Order/Toset/Instances/Fast/Int.agda | 13 |
| Cubical/Relation/Binary/Order/StrictOrder/Instances/Fast/Int.agda | 1 |
| Cubical/Relation/Binary/Order/Poset/Instances/Fast/Int.agda | 1 |
| Cubical/Relation/Binary/Order/Quoset/Instances/Fast/Int.agda | 1 |
| Cubical/Relation/Binary/Order/Pseudolattice/Instances/Fast/Int.agda | 1 |
| Cubical/Relation/Binary/Order/Proset/Instances/Fast/Int.agda | 1 |

## Replay

The [sorted inventory](checked.txt) contains one entry per upstream
path. Place `Checked528.agda` beside `cubical.agda-lib` with the first
line `module Checked528 where`. For each path, remove the extension,
replace slashes with dots and prepend `import `. Use LF line endings
including a final newline. Agda 2.8.0 accepted this importer with
`agda -i . Checked528.agda`. Its SHA-256 was
`d69759de8484096b4b2a01de27793193def7520f3a06810f10e0bb3075492b0d`.

Ag2O ran 58 reference checks on individual files and importers
with one worker per process. The 755 requested paths reduced to
exactly the 730 distinct entries above. No dependency is counted
merely because it was transitively imported.

Ag2O also rechecked all 1,187 standard library v2.4 files in two batches
of 1,024 and 163 with two workers. Output and warnings matched the
previous run byte for byte. All four modes agreed on the 139 local
Agda specification and proof files.

## Cost of inspecting the result

Take the declarations through `same` from the
[binary comparison test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
with `f $ a = f a`. Append eight copies of the following pair,
numbering the names from 0 through 7 and increasing both literals
by the same amount.

```agda
test0 : same (box 8000) (box 8000) ≡ true
test0 = refl
```

Agda 2.8.0 double-checked this control. Build with the pinned
OxCaml compiler on Apple Silicon. Warm both executables once.
Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Demo.agda`
in alternating order for [eight pairs](pairs.csv). All runs returned
identical output for 21 definitions. Other checks ran concurrently.
Medians below include process startup. CPU time is near timer resolution.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 8f94c0ff | 0.03 | 0.01 | 25,526,272 | 180,725,524 |
| [Observe tags](../../../decisions/1127_binary_observers.md) | 0.02 | 0.00 | 10,838,016 | 115,325,261 |
