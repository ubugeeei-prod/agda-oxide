# Copied instance field measurements

At default limits, `check --jobs 1 --diagnostics compact` against the
Cubical f92da774 checkout, baseline e957ff7b stopped at line 296
of `Categories/DistLatticeSheaf/Diagram.agda`. The patched build from
12355414 checked 207 definitions. The failing baseline is not a speed
comparison. Its dependent `Base.agda` reached an independent conflict
at line 149.

For an equal-output control, copy Diagram into a standalone module
DiagramControl with the library's options and qualify the single
projection at line 296 as `limF .LimCone.limCone`. Both executables
checked 207 definitions on this control. The wall clock and CPU
regressed in this one pair under concurrent builds. Retired instructions
and peak resident memory increased by less than 0.2% each. No speedup
is claimed.

| Input | Binary | Real s | User s | Maximum RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Diagram | e957ff7b | 27.74 | 27.35 | 2397454336 | 289235861309 |
| Diagram | patched | 30.68 | 29.49 | 2404958208 | 289407294424 |
| Control | e957ff7b | 30.96 | 29.57 | 2045607936 | 288526558190 |
| Control | patched | 35.27 | 32.61 | 2048016384 | 288610375721 |
